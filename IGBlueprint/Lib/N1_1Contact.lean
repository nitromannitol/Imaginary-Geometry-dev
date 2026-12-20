import IGBlueprint.Lib.N1_1Flat

/-! Stopping at a joint physical deadline, reciprocal control exit and lower
gap barrier, using only observations in logarithmic time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

theorem exists_first_contact {F : ℝ≥0 → Ω → ℝ}
    (ha : Adapted 𝓕 F) (hc : ∀ ω, Continuous (F · ω))
    (hh : ∀ ω, ∃ s, 0 ≤ F s ω) :
    ∃ τ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)) ∧
      ∀ ω, IsLeast {s | 0 ≤ F s ω} (τ ω) := by
  let τ (ω : Ω) := sInf {s | 0 ≤ F s ω}
  have hl (ω : Ω) : IsLeast {s | 0 ≤ F s ω} (τ ω) :=
    ⟨(isClosed_le continuous_const (hc ω)).csInf_mem (hh ω) (OrderBot.bddBelow _),
      fun _ h => csInf_le (OrderBot.bddBelow _) h⟩
  refine ⟨τ,?_,hl⟩
  intro s
  have he : {ω | (τ ω : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} =
      ⋂ n : ℕ, ⋃ d ∈ denseUpTo s,
        {ω | (0 : ℝ) - 1 / ((n : ℝ) + 1) < F d ω} := by
    ext ω
    simp only [mem_setOf_eq, WithTop.coe_le_coe, mem_iInter, mem_iUnion, exists_prop]
    rw [← exists_le_iff_dense (hc ω)]
    exact ⟨fun h => ⟨τ ω,h,(hl ω).1⟩, fun ⟨_,h,h'⟩ => ((hl ω).2 h').trans h⟩
  rw [he]
  refine MeasurableSet.iInter fun n =>
    MeasurableSet.biUnion (countable_denseUpTo s) fun d hd => ?_
  exact ((ha d).mono (𝓕.mono (le_of_mem_denseUpTo hd)) le_rfl) measurableSet_Ioi

/-- Here u and v are absolute physical times, x the original start, and
I the reciprocal integral already accumulated by time u. -/
def contactScore (u v x I k ε : ℝ) (g : ℝ → ℝ) (s : ℝ≥0) : ℝ :=
  max (u + physT g s - min v k) (max (ε - g s)
    (|g s - x| + |I + ∫ t in (0 : ℝ)..s, g t| - k))

theorem contactScore_nonneg (u v x I k ε : ℝ) (g : ℝ → ℝ) (s : ℝ≥0) :
    0 ≤ contactScore u v x I k ε g s ↔
    (v ≤ u + physT g s ∨ k ≤ u + physT g s) ∨
    g s ≤ ε ∨ k ≤ |g s - x| + |I + ∫ t in (0 : ℝ)..s, g t| := by
  simp only [contactScore, le_max_iff, sub_nonneg, min_le_iff]

theorem exists_contactScore (u v x I k : ℝ) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → ℝ} (hc : Continuous g) :
    ∃ s, 0 ≤ contactScore u v x I k ε g s := by
  by_cases h : ∃ s : ℝ≥0, g s ≤ ε
  · obtain ⟨s,hs⟩ := h
    exact ⟨s,(contactScore_nonneg ..).2 (.inr (.inl hs))⟩
  push Not at h
  obtain ⟨n,hn⟩ := exists_nat_ge ((v-u) / ε^2)
  have hb : (n : ℝ) * ε^2 ≤ physT g n := by
    have hconst : ∫ _t in (0 : ℝ)..(n : ℝ), ε^2 = (n : ℝ) * ε^2 := by
      rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
      ((hc.pow 2).intervalIntegrable _ _) fun t ht => ?_
    exact pow_le_pow_left₀ hε.le (h ⟨t,ht.1⟩).le _
  refine ⟨n,(contactScore_nonneg ..).2 (.inl (.inl ?_))⟩
  rw [NNReal.coe_natCast]
  linarith [(div_le_iff₀ (sq_pos_of_pos hε)).mp hn]

theorem contact_stop (u v x I k : ℝ) {ε : ℝ} (hε : 0 < ε)
    {X : Ω → ℝ → ℝ} (ha : Adapted 𝓕 (fun s ω => X ω s)) (hc : ∀ ω, Continuous (X ω)) :
    ∃ τ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)) ∧
      ∀ ω, IsLeast {s | 0 ≤ contactScore u v x I k ε (X ω) s} (τ ω) := by
  refine exists_first_contact (F := fun s ω => contactScore u v x I k ε (X ω) s)
    ?_ ?_ (fun ω => exists_contactScore u v x I k hε (hc ω))
  · intro t
    have hT : Measurable[𝓕 t] fun ω => physT (X ω) t :=
      (adapted_primitive ha hc (continuous_id'.pow 2) t).measurable
    have hI : Measurable[𝓕 t] fun ω => ∫ s in (0 : ℝ)..t, X ω s :=
      (adapted_primitive ha hc continuous_id' t).measurable
    exact ((measurable_const.add hT).sub measurable_const).max
      ((measurable_const.sub (ha t)).max
        (((continuous_abs.measurable.comp ((ha t).sub measurable_const)).add
          (continuous_abs.measurable.comp (measurable_const.add hI))).sub measurable_const))
  · intro ω
    have hT := (continuous_physT (hc ω)).comp NNReal.continuous_coe
    have hX := (hc ω).comp NNReal.continuous_coe
    have hI := (continuous_primitive0 (hc ω)).comp NNReal.continuous_coe
    exact ((continuous_const.add hT).sub continuous_const).max
      ((continuous_const.sub hX).max
        ((((hX.sub continuous_const).abs).add (continuous_const.add hI).abs).sub continuous_const))

end IGBlueprint.Lib.N1_1.GapCutoff
