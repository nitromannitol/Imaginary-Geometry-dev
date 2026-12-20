import IGBlueprint.Lib.N30_2PlanarSquare
import Mathlib.MeasureTheory.Function.L2Space

/-! Local L² control from an ordinary square average and a prescribed
unit-mass smooth anchor, as required for a Greenian domain's energy
completion. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N30_2MeanAnchor

open N30_2PlanarSquare

/-- A continuous function is integrable on each finite mesh square. -/
theorem integrableOn_meshSquare {f : ℂ → ℝ} (hf : Continuous f) (a c l : ℝ) :
    IntegrableOn f (meshSquare a c l) := by
  let K := Complex.equivRealProdCLM.symm '' (Icc a (a+l) ×ˢ Icc c (c+l))
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  refine (hf.continuousOn.integrableOn_compact hk).mono_set ?_
  intro z hz
  refine ⟨(z.re,z.im),?_ ,?_⟩
  · exact (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) hz
  · rw [Complex.equivRealProdCLM_symm_apply,Complex.re_add_im]

/-- Area of a half-open square expressed as an integral of one. -/
theorem square_area (a c : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    ∫ _z in meshSquare a c l, (1 : ℝ) = l^2 := by
  rw [integral_meshSquare continuous_const a c hl]
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one]
  ring

/-- Squared deviation from the actual Lebesgue average over the square. -/
theorem integral_sq_sub_mean {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (a c : ℝ) {l : ℝ} (hl : 0 < l) :
    let m := (∫ z in meshSquare a c l, f z)/l^2
    ∫ z in meshSquare a c l, (f z-m)^2 ≤ 2*l^2*∫ z in meshSquare a c l, ‖fderiv ℝ f z‖^2 := by
  let K := meshSquare a c l
  let m := (∫ z in K, f z)/l^2
  let g (z : ℂ) := f z-m
  have hg : ContDiff ℝ 1 g := hf.sub contDiff_const
  have hzero : ∫ z in K, g z = 0 := by
    have hfi := integrableOn_meshSquare hf.continuous a c l
    have hi := integrableOn_meshSquare (f := fun _ => m) continuous_const a c l
    unfold g
    rw [integral_sub hfi hi]
    have he : ∫ _ : ℂ in K, m = m*l^2 := by
      calc
        ∫ _ : ℂ in K, m = ∫ _ : ℂ in K, m*1 := by simp
        _ = _ := by rw [integral_const_mul,square_area a c hl.le]
    rw [he]
    unfold m
    field_simp [hl.ne']
    exact sub_self _
  have he : ∀ z, fderiv ℝ g z = fderiv ℝ f z := by
    intro z
    unfold g
    rw [fderiv_fun_sub (hf.differentiable one_ne_zero z) (differentiableAt_const m),fderiv_const_apply,sub_zero]
  have h := planar_square_poincare hg hl hzero
  simpa only [g,he] using h

/-- Cauchy–Schwarz for a product of two actual real L² functions, in
squared integral form. -/
theorem sq_integral_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x*g x ∂μ)^2 ≤ (∫ x, f x^2 ∂μ)*(∫ x, g x^2 ∂μ) := by
  have he : ⟪hf.toLp f,hg.toLp g⟫ = ∫ x, f x*g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hfx hgx
    rw [hfx,hgx,RCLike.inner_apply,conj_trivial,mul_comm]
  have hnorm {u : X → ℝ} (hu : MemLp u 2 μ) : ‖hu.toLp u‖^2 = ∫ x, u x^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx,RCLike.inner_apply,conj_trivial,pow_two]
  have hcs := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 hcs
  rw [sq_abs,he,mul_pow,hnorm hf,hnorm hg] at hsq
  exact hsq

end IGBlueprint.Lib.N30_2MeanAnchor
