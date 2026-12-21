import IGBlueprint.Lib.ChartGirs
import Mathlib.Topology.Order.ProjIcc

/-! The bounded correction process of a localized chart can be
tilted directly, without a common deterministic spatial rectangle. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β C : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}

theorem tilt_local_chart (hβ : IsFilteredBrownianReal 𝓕 β P) (hβc : ∀ ω, Continuous (β · ω))
    (hm : Adapted 𝓕 C) (hc : ∀ ω, Continuous (C · ω))
    {L A K : ℝ} (hL : 0≤L) (hA : 0≤A)
    (hC : ∀ t ω, t≤σ ω → |C t ω|≤L)
    (hσ : ∀ ω, (σ ω:ℝ)≤K) (hb : ∀ t ω, |β (min t (σ ω)) ω|≤A)
    (hcap : ∀ ω, A+L*(σ ω:ℝ)≤K) :
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧ ∃ M : ℝ≥0 → Ω → ℝ,
      IsFilteredBrownianReal 𝓕 M Q ∧ (∀ ω, Continuous (M · ω)) ∧
      (∀ t ω, |M (min t (σ ω)) ω|≤K) ∧
      ∀ ω, ∀ t≤σ ω, M t ω=β t ω+∫ r in (0:ℝ)..t, C r.toNNReal ω := by
  have := hβ.isProbabilityMeasure'
  let F := fun x : ℝ => (projIcc (-L) L (neg_le_self hL) x : ℝ)
  have hF (x) : |F x|≤L := abs_le.mpr (projIcc _ _ (neg_le_self hL) x).property
  obtain ⟨Q,hQ,M,hM,hMc,hchange⟩ := ChartGirs.exists_girsanov hβ hβc (Y := C)
    hm hc (F := F) (by unfold F; fun_prop) hF K.toNNReal
  have heq (ω : Ω) (t : ℝ≥0) (ht : t≤σ ω) :
      M t ω=β t ω+∫ r in (0:ℝ)..t,C r.toNNReal ω := by
    have ht' : t≤K.toNNReal := NNReal.coe_le_coe.1
      (((NNReal.coe_le_coe.2 ht).trans (hσ ω)).trans (Real.le_coe_toNNReal K))
    rw [hchange ω t ht']
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.coe_nonneg] at hr
    exact congrArg Subtype.val (projIcc_of_mem (neg_le_self hL) (abs_le.mp (hC _ ω
      ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht))))
  refine ⟨Q,hQ,M,hM,hMc,?_,heq⟩
  intro t ω
  rw [heq ω _ (min_le_right _ _)]
  refine (abs_add_le _ _).trans ((add_le_add (hb t ω) ?_).trans (hcap ω))
  let s := min t (σ ω)
  have hu : ∀ u ∈ uIoc 0 (s:ℝ), ‖C u.toNNReal ω‖≤L := by
    intro u hu
    rw [uIoc_of_le s.coe_nonneg] at hu
    rw [Real.norm_eq_abs]
    exact hC _ _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans (min_le_right _ _))
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hu
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg s.coe_nonneg] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (min_le_right _ _)) hL)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.tilt_local_chart
