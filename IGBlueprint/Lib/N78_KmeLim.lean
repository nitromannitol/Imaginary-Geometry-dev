import IGBlueprint.Lib.N78_KmvWrd

/-!
# Node 78.1, `FlowMeasStmt`: a limit along the times before `T` as a limit over one countable index

`limUnder_eq`: for `f` continuous before `T`, the limit of `f` along the times `t = 0` or `t < T` is the limit of `f (rho T u)` along the rational
`u` in `[0,1)`. The two have the same limit points, so the two values of `limUnder` agree also when there is no limit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Kme

/-- The times before `T`, with the time `0`. -/
def before (T : ℝ≥0∞) : Set ℝ≥0 := {t | t = 0 ∨ (t : ℝ≥0∞) < T}

/-- The time at the parameter `v` of `[0,1)`. -/
def rho (T : ℝ≥0∞) (v : ℝ) : ℝ≥0 := if T = ⊤ then (v / (1 - v)).toNNReal else v.toNNReal * T.toNNReal

theorem meas_rho (v : ℝ) : Measurable fun T => rho T v :=
  Measurable.ite (measurableSet_singleton ⊤) measurable_const (measurable_const.mul ENNReal.measurable_toNNReal)

theorem rho_mem (T : ℝ≥0∞) {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) : rho T v ∈ before T := by
  unfold rho before
  split_ifs with h
  · rw [h]; exact Or.inr ENNReal.coe_lt_top
  · rcases eq_or_ne T 0 with h0 | h0
    · left; rw [h0]; simp
    · right
      have hp : 0 < T.toNNReal := ENNReal.toNNReal_pos h0 h
      have h1 : v.toNNReal < 1 := by rw [Real.toNNReal_lt_one]; exact hv.2
      have h2 : v.toNNReal * T.toNNReal < T.toNNReal := by
        calc v.toNNReal * T.toNNReal < 1 * T.toNNReal := mul_lt_mul_of_pos_right h1 hp
          _ = _ := one_mul _
      exact (ENNReal.coe_lt_coe.2 h2).trans_eq (ENNReal.coe_toNNReal h)

theorem frac_mono {u v : ℝ} (hv : v < 1) (h : u ≤ v) : u / (1 - u) ≤ v / (1 - v) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem rho_mono (T : ℝ≥0∞) {u v : ℝ} (hv : v < 1) (h : u ≤ v) : rho T u ≤ rho T v := by
  unfold rho
  split_ifs
  · exact Real.toNNReal_le_toNNReal (frac_mono hv h)
  · exact mul_le_mul_left (Real.toNNReal_le_toNNReal h) _

/-- Each later time is reached at a later parameter. -/
theorem rho_onto (T : ℝ≥0∞) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) {t : ℝ≥0} (ht : t ∈ before T) (h : rho T u ≤ t) :
    ∃ v ∈ Ico u 1, rho T v = t := by
  have key : ∃ v ∈ Ico (0 : ℝ) 1, rho T v = t := by
    unfold rho
    by_cases hT : T = ⊤
    · have h1 : (0 : ℝ) < 1 + t := by positivity
      refine ⟨t / (1 + t), ⟨by positivity, by rw [div_lt_one h1]; linarith⟩, ?_⟩
      rw [ite_eq_left hT]
      have h2 : (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t := by field_simp; ring
      rw [h2, Real.toNNReal_coe]
    · rcases eq_or_ne T 0 with h0 | h0
      · refine ⟨0, ⟨le_rfl, one_pos⟩, ?_⟩
        rw [ite_eq_right hT]
        rcases ht with ht | ht
        · rw [ht]; simp
        · rw [h0] at ht; exact absurd ht not_lt_zero
      · have hp : 0 < T.toNNReal := ENNReal.toNNReal_pos h0 hT
        have ht' : t < T.toNNReal := by
          rcases ht with ht | ht
          · rw [ht]; exact hp
          · exact ENNReal.coe_lt_coe.1 (ht.trans_eq (ENNReal.coe_toNNReal hT).symm)
        refine ⟨((t / T.toNNReal : ℝ≥0) : ℝ), ⟨NNReal.coe_nonneg _, ?_⟩, ?_⟩
        · exact_mod_cast (div_lt_one hp).2 ht'
        · rw [ite_eq_right hT, Real.toNNReal_coe, div_mul_cancel₀ _ hp.ne']
  obtain ⟨v, hv, e⟩ := key
  rcases le_total u v with h1 | h1
  · exact ⟨v, ⟨h1, hv.2⟩, e⟩
  · exact ⟨u, ⟨le_rfl, hu.2⟩, le_antisymm h (e ▸ rho_mono T hu.2 h1)⟩

theorem rho_cont (T : ℝ≥0∞) : ContinuousOn (rho T) (Ico 0 1) := by
  unfold rho
  split_ifs
  · exact continuous_real_toNNReal.comp_continuousOn
      (continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun v hv => (sub_pos.2 hv.2).ne')
  · exact (continuous_real_toNNReal.mul continuous_const).continuousOn

/-- The rational parameters. -/
abbrev Par : Type := {u : ℚ // (u : ℝ) ∈ Ico (0 : ℝ) 1}

theorem par_nonempty : Nonempty Par := ⟨⟨0, by simp⟩⟩

theorem par_after {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) : ∃ u : Par, v < ((u : ℚ) : ℝ) := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hv.2
  exact ⟨⟨q, hv.1.trans h1.le, h2⟩, h1⟩

theorem tendsto_iff {T : ℝ≥0∞} {f : ℝ≥0 → ℝ} (hf : ContinuousOn f (before T)) (c : ℝ) :
    Tendsto (fun t : before T => f t) atTop (𝓝 c) ↔ Tendsto (fun u : Par => f (rho T ((u : ℚ) : ℝ))) atTop (𝓝 c) := by
  have := par_nonempty
  have : Nonempty (before T) := ⟨⟨0, Or.inl rfl⟩⟩
  constructor
  · intro h
    refine h.comp (f := fun u : Par => (⟨rho T ((u : ℚ) : ℝ), rho_mem T u.2⟩ : before T)) ?_
    refine tendsto_atTop_atTop_of_monotone (fun u v huv => ?_) fun t => ?_
    · exact rho_mono T v.2.2 (by exact_mod_cast huv)
    · obtain ⟨v, hv, e⟩ := rho_onto T (u := 0) ⟨le_rfl, one_pos⟩ t.2 (by
        have h0 : rho T 0 = 0 := by unfold rho; split_ifs <;> simp
        rw [h0]; exact zero_le)
      obtain ⟨u, hu⟩ := par_after hv
      exact ⟨u, by show (t : ℝ≥0) ≤ rho T _; rw [← e]; exact rho_mono T u.2.2 hu.le⟩
  · intro h
    rw [Metric.tendsto_atTop] at h ⊢
    intro ε hε
    obtain ⟨u₀, h0⟩ := h (ε / 2) (half_pos hε)
    refine ⟨⟨rho T ((u₀ : ℚ) : ℝ), rho_mem T u₀.2⟩, fun t ht => ?_⟩
    obtain ⟨v, hv, e⟩ := rho_onto T u₀.2 t.2 ht
    have hv0 : v ∈ Ico (0 : ℝ) 1 := ⟨u₀.2.1.trans hv.1, hv.2⟩
    have hg : ContinuousOn (fun v => f (rho T v)) (Ico 0 1) := hf.comp (rho_cont T) fun v hv => rho_mem T hv
    have h1 : v ∈ closure (Ioo v 1 ∩ range ((↑) : ℚ → ℝ)) := by
      have h2 : Ioo v 1 ⊆ closure (Ioo v 1 ∩ range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
      refine closure_minimal h2 isClosed_closure ?_
      rw [closure_Ioo hv.2.ne]
      exact ⟨le_rfl, hv.2.le⟩
    have h3 : ContinuousWithinAt (fun v => f (rho T v)) (Ioo v 1 ∩ range ((↑) : ℚ → ℝ)) v :=
      (hg v hv0).mono fun r hr => ⟨hv0.1.trans hr.1.1.le, hr.1.2⟩
    have h4 : f (rho T v) ∈ Metric.closedBall c (ε / 2) := by
      refine closure_minimal ?_ Metric.isClosed_closedBall (h3.mem_closure_image h1)
      rintro _ ⟨_, ⟨hr, q, rfl⟩, rfl⟩
      exact (h0 ⟨q, hv0.1.trans hr.1.le, hr.2⟩ (show (u₀ : ℚ) ≤ q by exact_mod_cast hv.1.trans hr.1.le)).le
    show dist (f t) c < ε
    rw [← e]
    exact (Metric.mem_closedBall.1 h4).trans_lt (half_lt_self hε)

/-- **The limit over the countable index**, whether it exists or not. -/
theorem limUnder_eq {T : ℝ≥0∞} {f : ℝ≥0 → ℝ} (hf : ContinuousOn f (before T)) :
    limUnder (atTop : Filter (before T)) (fun t => f t) = limUnder (atTop : Filter Par) fun u => f (rho T ((u : ℚ) : ℝ)) := by
  unfold limUnder lim
  congr 1
  funext c
  exact propext (tendsto_iff hf c)

end IGBlueprint.Lib.N78_Kme
