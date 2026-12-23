import IGBlueprint.Lib.N11_1FinFinB
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N2_3Phys

/-!
# Node 11.1, `Finish`, part E: the path of a stage on a clock without a pause

The path of a stage is `ofFun γ` with `γ v = η (ρ v)` for `v < 1`, where `ρ` is an increasing homeomorphism from `[0, 1)`
onto the times before the lifetime, with inverse `σ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinFin

open IGBlueprint

local notation "I" => unitInterval

structure Par (a : Stage) (γ : ℝ → Sph) (ρ : ℝ → ℝ≥0) (σ : ℝ≥0 → ℝ) : Prop where
  path : a.path = Curve.ofFun γ
  cont : ContinuousOn γ I
  shut : ∀ v ∈ I, γ v ∈ closure half
  val : ∀ v ∈ Ico (0 : ℝ) 1, γ v = pt (a.η (ρ v)) ∧ (ρ v : ℝ≥0∞) < a.life
  zero : ρ 0 = 0
  zero' : σ 0 = 0
  rmono : StrictMonoOn ρ (Ico 0 1)
  rcont : ContinuousOn ρ (Ico 0 1)
  smem : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → σ t ∈ Ico (0 : ℝ) 1 ∧ ρ (σ t) = t
  smono : StrictMonoOn σ {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}
  scont : ContinuousOn σ {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}

variable {a : Stage}

theorem par_top (ha : a.generated) (hl : a.life = ⊤) :
    Par a a.fromTime (fun v => (v / (1 - v)).toNNReal) (fun t => t / (1 + t)) where
  path := rfl
  cont := N4_3Start.fromTime_continuousOn ha
  shut v _ := N2_3.fromTime_mem ha v
  val v hv := ⟨by simp only [Stage.fromTime]; rw [ite_eq_left hv.2], by rw [hl]; exact ENNReal.coe_lt_top⟩
  zero := by simp
  zero' := by simp
  rmono v hv w hw hvw := by
    have h1 := sub_pos.2 hv.2
    have h2 := sub_pos.2 hw.2
    refine (Real.toNNReal_lt_toNNReal_iff (div_pos (hv.1.trans_lt hvw) h2)).2 ?_
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith
  rcont := by
    refine continuous_real_toNNReal.comp_continuousOn ?_
    exact continuousOn_id.div (by fun_prop) fun v hv => (sub_pos.2 hv.2).ne'
  smem t _ := by
    have h1 : (0 : ℝ) < 1 + t := by positivity
    refine ⟨⟨by positivity, (div_lt_one h1).2 (by linarith)⟩, ?_⟩
    have e : (t / (1 + t) / (1 - t / (1 + t)) : ℝ) = t := by field_simp; ring
    rw [e, Real.toNNReal_coe]
  smono t _ u _ htu := by
    have h : (t : ℝ) < u := htu
    beta_reduce
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  scont := by
    refine Continuous.continuousOn ?_
    exact NNReal.continuous_coe.div (by fun_prop) fun t => by positivity

/-- The clock of a stage with a finite lifetime. -/
theorem fin_path (ha : a.generated) {l : ℝ≥0} (hl : a.life = l) (h0 : 0 < l) :
    a.path = Curve.ofFun fun v => pt (a.η (l * v.toNNReal)) := by
  have hη := N4_3Start.eta_continuous ha
  have h0' : (0 : ℝ) < l := h0
  have hpos : ∀ v ∈ I, 0 < max (l * (1 - v)) v := fun v hv => by
    rcases hv.2.lt_or_eq with h | rfl
    · exact lt_max_of_lt_left (mul_pos h0' (sub_pos.2 h))
    · exact lt_max_of_lt_right one_pos
  have e : a.path = Curve.ofFun ((fun v : ℝ => pt (a.η (l * v.toNNReal))) ∘ fun v : ℝ =>
      v / max (l * (1 - v)) v) := by
    refine N5_2.ofFun_congr fun v hv => ?_
    have hm := hpos v hv
    show a.fromTime v = pt (a.η (l * (v / max (l * (1 - v)) v).toNNReal))
    unfold Stage.fromTime
    split_ifs with h
    · have h1 := sub_pos.2 h
      rcases le_total v (l * (1 - v)) with h2 | h2
      · rw [max_eq_left h2]
        congr 2
        rw [← NNReal.coe_inj, NNReal.coe_mul, Real.coe_toNNReal _ (div_nonneg hv.1 h1.le),
          Real.coe_toNNReal _ (div_nonneg hv.1 (by positivity))]
        field_simp
      · have hv0 : 0 < v := (by positivity : (0 : ℝ) < l * (1 - v)).trans_le h2
        rw [max_eq_right h2, div_self hv0.ne', Real.toNNReal_one, mul_one]
        have h3 : l ≤ (v / (1 - v)).toNNReal := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg hv.1 h1.le), le_div_iff₀ h1]
          exact h2
        rw [ha.2.2.1 _ (by rw [hl]; exact ENNReal.coe_le_coe.2 h3), hl, ENNReal.toNNReal_coe]
    · have hv1 : v = 1 := le_antisymm hv.2 (not_lt.1 h)
      subst hv1
      rw [Stage.endPoint, hl, ite_eq_right ENNReal.coe_ne_top, ENNReal.toNNReal_coe]
      simp
  rw [e]
  refine N5_2.ofFun_comp ?_ (fun v hv => ⟨div_nonneg hv.1 (hpos v hv).le,
    (div_le_one (hpos v hv)).2 (le_max_right _ _)⟩) ?_ ?_ (by simp) (by simp)
  · exact (OnePoint.continuous_coe.comp (hη.comp
      (continuous_const.mul continuous_real_toNNReal))).continuousOn
  · exact continuousOn_id.div (by fun_prop) fun v hv => (hpos v hv).ne'
  · intro v hv w hw hvw
    beta_reduce
    rw [div_le_div_iff₀ (hpos v hv) (hpos w hw)]
    rcases le_total w (l * (1 - w)) with h | h
    · rw [max_eq_left h]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (l * (1 - v)) v) hw.1
      nlinarith
    · rw [max_eq_right h, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hw.1

theorem par_fin (ha : a.generated) {l : ℝ≥0} (hl : a.life = l) (h0 : 0 < l) :
    Par a (fun v => pt (a.η (l * v.toNNReal))) (fun v => l * v.toNNReal) (fun t => t / l) where
  path := fin_path ha hl h0
  cont := (OnePoint.continuous_coe.comp ((N4_3Start.eta_continuous ha).comp
      (continuous_const.mul continuous_real_toNNReal))).continuousOn
  shut v _ := N2_9.pt_mem_closure_half (N2_3.eta_im_nonneg ha _)
  val v hv := ⟨rfl, by
    rw [hl, ENNReal.coe_lt_coe]
    refine mul_lt_of_lt_one_right h0 ?_
    rw [← Real.toNNReal_one]
    exact (Real.toNNReal_lt_toNNReal_iff one_pos).2 hv.2⟩
  zero := by simp
  zero' := by simp
  rmono v hv w hw hvw :=
    mul_lt_mul_of_pos_left ((Real.toNNReal_lt_toNNReal_iff (hv.1.trans_lt hvw)).2 hvw) h0
  rcont := (continuous_const.mul continuous_real_toNNReal).continuousOn
  smem t ht := by
    rw [hl, ENNReal.coe_lt_coe] at ht
    have h0' : (0 : ℝ) < l := h0
    refine ⟨⟨by positivity, (div_lt_one h0').2 ht⟩, ?_⟩
    rw [← NNReal.coe_inj, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    field_simp
  smono t _ u _ htu := div_lt_div_of_pos_right (NNReal.coe_lt_coe.2 htu) (NNReal.coe_pos.2 h0)
  scont := (NNReal.continuous_coe.div_const _).continuousOn

/-- **Every stage with a positive lifetime has such a clock.** -/
theorem exists_par (ha : a.generated) (h0 : 0 < a.life) : ∃ γ ρ σ, Par a γ ρ σ := by
  by_cases hl : a.life = ⊤
  · exact ⟨_, _, _, par_top ha hl⟩
  · exact ⟨_, _, _, par_fin ha (ENNReal.coe_toNNReal hl).symm (ENNReal.toNNReal_pos h0.ne' hl)⟩

end IGBlueprint.Lib.N11_1FinFin
