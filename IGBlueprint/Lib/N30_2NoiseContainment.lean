import IGBlueprint.Lib.N30_2ReadIndependence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Conditional noise vanishes on a containment event when every
record-germ event there has the same conditional reading given the
ambient field as it has given the localized field. -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N30_2NoiseContainment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Conditional expectation of an indicator has values in `[0,1]`
almost surely for every ambient sub-sigma algebra. -/
theorem condExp_indicator_bounds {H : MeasurableSpace Ω} (hH : H ≤ mΩ) {B : Set Ω}
    (hB : MeasurableSet[mΩ] B) : ∀ᵐ ω ∂μ, 0 ≤ condExp H μ (B.indicator (1 : Ω → ℝ)) ω ∧
      condExp H μ (B.indicator (1 : Ω → ℝ)) ω ≤ 1 := by
  letI := mΩ
  let Y := B.indicator (1 : Ω → ℝ)
  have hYi : Integrable Y μ := (integrable_const (1 : ℝ)).indicator hB
  have hn := condExp_nonneg (m := H) (μ := μ) (f := Y) (ae_of_all _ fun ω => by simp [Y,Set.indicator_nonneg])
  have hupper : Y ≤ᵐ[μ] (1 : Ω → ℝ) := ae_of_all _ fun ω => by by_cases hω : ω ∈ B <;> simp [Y,hω]
  have hu := condExp_mono (m := H) hYi (integrable_const (1 : ℝ)) hupper
  rw [condExp_const hH] at hu
  filter_upwards [hn,hu] with ω hl hh using ⟨hl,hh⟩

/-- The integral against a bounded indicator equals the integral against
its conditional expectation when the other factor is observed. -/
theorem integral_mul_condExp_indicator {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    {Y : Ω → ℝ} (hYi : Integrable Y μ) (hYm : AEStronglyMeasurable[H] Y μ)
    {B : Set Ω} (hB : MeasurableSet[mΩ] B) :
    (∫ ω in B, Y ω ∂μ) = ∫ ω, Y ω * condExp H μ (B.indicator (1 : Ω → ℝ)) ω ∂μ := by
  letI := mΩ
  let Z := B.indicator (1 : Ω → ℝ)
  have hZ : Integrable Z μ := (integrable_const (1 : ℝ)).indicator hB
  have hYZ : Integrable (Y * Z) μ := hYi.mul_bdd (c := 1) hZ.aestronglyMeasurable (ae_of_all _ fun ω => by
    by_cases hω : ω ∈ B <;> simp [Z,hω])
  have he : (∫ ω in B, Y ω ∂μ) = ∫ ω, Y ω*Z ω ∂μ := by
    rw [← integral_indicator hB]
    congr 1
    funext ω
    by_cases hω : ω ∈ B <;> simp [Z,hω]
  rw [he]
  change (∫ ω, (Y*Z) ω ∂μ) = _
  rw [← integral_condExp (m := H) hH (f := Y*Z)]
  exact integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left hYm hYZ hZ)

/-- If the localized-field conditional mean of a scalar noise is zero,
the labelled-germ containment test makes its conditional mean zero on
the actual containment event. -/
theorem condExp_zero_on_of_containment {G H J : MeasurableSpace Ω}
    (hG : G ≤ mΩ) (hH : H ≤ mΩ) (hJ : J ≤ mΩ)
    {Y : Ω → ℝ} (hYi : Integrable Y μ) (hYm : AEStronglyMeasurable[H] Y μ)
    (hzero : condExp J μ Y =ᵐ[μ] 0) {E : Set Ω} (hE : MeasurableSet[G] E)
    (htest : ∀ B, MeasurableSet[G] B → condExp H μ ((E ∩ B).indicator (1 : Ω → ℝ)) =ᵐ[μ]
      condExp J μ ((E ∩ B).indicator (1 : Ω → ℝ))) :
    condExp G μ Y =ᵐ[μ.restrict E] 0 := by
  letI := mΩ
  have hEμ := hG E hE
  have h0 : (fun _ : Ω => (0 : ℝ)) =ᵐ[μ.restrict E] condExp G (μ.restrict E) Y := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hG hYi.restrict
      (fun B _ _ => integrableOn_zero) (fun B hB _ => ?_) stronglyMeasurable_zero.aestronglyMeasurable
    rw [integral_zero,Measure.restrict_restrict (hG B hB),inter_comm]
    let F := E ∩ B
    have hFm : MeasurableSet[mΩ] F := hEμ.inter (hG B hB)
    let Z := F.indicator (1 : Ω → ℝ)
    have hZ : Integrable Z μ := (integrable_const (1 : ℝ)).indicator hFm
    have htest' : condExp H μ Z =ᵐ[μ] condExp J μ Z := htest B hB
    have hInt := integral_mul_condExp_indicator hH hYi hYm hFm
    have hInt' : (∫ ω in F, Y ω ∂μ) = ∫ ω, Y ω*condExp J μ Z ω ∂μ :=
      hInt.trans (integral_congr_ae (htest'.mono (fun ω hw => congrArg (Y ω * ·) hw)))
    have hBnd : ∀ᵐ ω ∂μ, ‖condExp J μ Z ω‖ ≤ 1 := (condExp_indicator_bounds hJ hFm).mono fun ω hω => by
      rw [Real.norm_eq_abs,abs_of_nonneg hω.1]; exact hω.2
    have hprod : Integrable (Y * condExp J μ Z) μ := hYi.mul_bdd integrable_condExp.aestronglyMeasurable hBnd
    have hpull := condExp_mul_of_aestronglyMeasurable_right (m := J)
      (f := Y) (g := condExp J μ Z) stronglyMeasurable_condExp.aestronglyMeasurable hprod hYi
    rw [hInt']
    change 0 = ∫ ω, (Y*condExp J μ Z) ω ∂μ
    rw [← integral_condExp (m := J) hJ (f := Y * condExp J μ Z)]
    have hprod0 : (condExp J μ Y * condExp J μ Z) =ᵐ[μ] (0 : Ω → ℝ) := hzero.mono fun ω hw => by
      change condExp J μ Y ω*condExp J μ Z ω=0
      change condExp J μ Y ω = 0 at hw
      rw [hw,zero_mul]
    rw [integral_congr_ae (hpull.trans hprod0)]
    simp
  exact ((condExp_restrict_ae_eq_restrict hG hE hYi).symm.trans h0.symm)

end IGBlueprint.Lib.N30_2NoiseContainment
