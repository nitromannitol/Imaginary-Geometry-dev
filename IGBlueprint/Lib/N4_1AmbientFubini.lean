import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passing from the pointwise integrated innovation to tested means.
Local L¹ convergence on the product of path space and parameter space
implies convergence in probability of the ambient test readings. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} {Q : Measure Z} [IsFiniteMeasure P] [IsFiniteMeasure Q]

/-- Integration over the spatial coordinate contracts the L¹ difference,
and hence preserves convergence in probability of the tested values. -/
theorem ambient_fubini_product_L1 {F : ℕ → Ω × Z → ℝ} {D : Ω × Z → ℝ}
    (hF : ∀ n, Integrable (F n) (P.prod Q)) (hD : Integrable D (P.prod Q))
    (hJ : Tendsto (fun n => ∫ p, ‖F n p - D p‖ ∂P.prod Q) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => ∫ z, F n (ω,z) ∂Q) atTop (fun ω => ∫ z, D (ω,z) ∂Q) := by
  let G (n : ℕ) (p : Ω × Z) := F n p - D p
  have hG (n : ℕ) : Integrable (G n) (P.prod Q) := (hF n).sub hD
  let A (n : ℕ) (ω : Ω) := ∫ z, F n (ω,z) ∂Q
  let B (ω : Ω) := ∫ z, D (ω,z) ∂Q
  have hAi (n : ℕ) : Integrable (A n) P := (hF n).integral_prod_left
  have hBi : Integrable B P := hD.integral_prod_left
  have hL : Tendsto (fun n => ∫ ω, ‖A n ω - B ω‖ ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hJ
    rw [integral_prod _ (hG n).norm]
    refine integral_mono_ae ((hAi n).sub hBi).norm (hG n).norm.integral_prod_left ?_
    filter_upwards [(hF n).prod_right_ae,hD.prod_right_ae] with ω h1 h2
    dsimp only [A,B,G]
    rw [← integral_sub h1 h2]
    exact norm_integral_le_integral_norm _
  have hLp : Tendsto (fun n => eLpNorm (A n - B) 1 P) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL
    simp only [Function.comp_def,ENNReal.ofReal_zero] at h
    refine h.congr fun n => ?_
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm ((hAi n).sub hBi)]
    rfl
  exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun n => (hAi n).aestronglyMeasurable)
    hBi.aestronglyMeasurable hLp

/-- A dominated pointwise L¹ limit of the integrated innovation gives the
limit of its spatially tested versions. The spatial measure can include the
absolute weight of the test, or be a compact observation restriction. -/
theorem ambient_fubini_tendstoInMeasure {F : ℕ → Ω × Z → ℝ} {D : Ω × Z → ℝ}
    (hF : ∀ n, Integrable (F n) (P.prod Q)) (hD : Integrable D (P.prod Q))
    {b : Z → ℝ} (hb : Integrable b Q)
    (hbound : ∀ n, ∀ᵐ z ∂Q, (∫ ω, ‖F n (ω,z) - D (ω,z)‖ ∂P) ≤ b z)
    (hpoint : ∀ᵐ z ∂Q, Tendsto (fun n => ∫ ω, ‖F n (ω,z) - D (ω,z)‖ ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => ∫ z, F n (ω,z) ∂Q) atTop (fun ω => ∫ z, D (ω,z) ∂Q) := by
  let G (n : ℕ) (p : Ω × Z) := F n p - D p
  have hG (n : ℕ) : Integrable (G n) (P.prod Q) := (hF n).sub hD
  have hJ : Tendsto (fun n => ∫ p, ‖G n p‖ ∂P.prod Q) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence b
      (fun n => (hG n).norm.integral_prod_right.aestronglyMeasurable) hb
      (fun n => (hbound n).mono fun z hz => by
        rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hz) hpoint
    simp only [integral_zero] at h
    have he (n : ℕ) : (∫ p, ‖G n p‖ ∂P.prod Q) = ∫ z, ∫ ω, ‖F n (ω,z) - D (ω,z)‖ ∂P ∂Q :=
      integral_prod_symm _ (hG n).norm
    simpa only [he] using h
  exact ambient_fubini_product_L1 hF hD hJ

end IGBlueprint.Lib.N4_1
