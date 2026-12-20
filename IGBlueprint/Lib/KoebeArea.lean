import IGBlueprint.Lib.Koebe
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Ingredients for a change-of-variables proof of the first exterior area coefficient bound.
On the outer circle a real-linear correction cancels the leading inverse-power term. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.KoebeArea

/-- Retaining two Fourier modes in Parseval's identity gives the corresponding lower bound
on the squared norm integral. -/
theorem two_modes_le_integral {a b : ℝ} {f : ℝ → ℂ} (hab : a < b)
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) {i j : ℤ} (hij : i ≠ j) :
    ‖fourierCoeffOn hab f i‖ ^ 2 + ‖fourierCoeffOn hab f j‖ ^ 2 ≤
      (b - a)⁻¹ * ∫ x in a..b, ‖f x‖ ^ 2 := by
  have hsum := hasSum_sq_fourierCoeffOn hab hf
  have h := hsum.summable.sum_le_tsum ({i, j} : Finset ℤ) (fun _ _ => sq_nonneg _)
  simpa [Finset.sum_pair hij, hsum.tsum_eq, smul_eq_mul] using h

/-- On every compact subdisk the remainder after the linear Taylor term is bounded by a
constant times the square of the radius at the evaluation point. -/
theorem exists_quadratic_remainder {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ C ≥ 0, ∀ z ∈ closedBall (0 : ℂ) r,
      ‖f z - f 0 - z * deriv f 0‖ ≤ C * ‖z‖ ^ 2 := by
  let A := dslope f 0
  let B := dslope A 0
  have hAd : DifferentiableOn ℂ A (ball 0 1) := Koebe.differentiableOn_phi hf
  have hBd : DifferentiableOn ℂ B (ball 0 1) := Koebe.differentiableOn_phi hAd
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr'
  obtain ⟨w, _, hw⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ (hBd.continuousOn.norm.mono hsub)
  refine ⟨‖B w‖, norm_nonneg _, fun z hz => ?_⟩
  have hA : z * A z = f z - f 0 := by simpa [A] using sub_smul_dslope f 0 z
  have hB : z * B z = A z - deriv f 0 := by
    simpa only [B, A, sub_zero, smul_eq_mul, dslope_same] using sub_smul_dslope A 0 z
  have heq : f z - f 0 - z * deriv f 0 = z ^ 2 * B z := by
    linear_combination -hA - z * hB
  rw [heq, norm_mul, norm_pow, mul_comm (‖z‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right (hw hz) (sq_nonneg _)

/-- The real-linear correction used on the outer circle. -/
def ellipseCorrection (c : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  LinearMap.id - (Algebra.lmul ℝ ℂ c).comp Complex.conjAe.toLinearEquiv.toLinearMap

@[simp] theorem ellipseCorrection_apply (c z : ℂ) :
    ellipseCorrection c z = z - c * conj z := rfl

theorem det_ellipseCorrection (c : ℂ) :
    LinearMap.det (ellipseCorrection c) = 1 - ‖c‖ ^ 2 := by
  have hM : LinearMap.toMatrix basisOneI basisOneI (ellipseCorrection c) =
      !![1 - c.re, -c.im; -c.im, 1 + c.re] := by
    ext i j
    simp only [LinearMap.toMatrix_apply, ellipseCorrection_apply, coe_basisOneI, coe_basisOneI_repr,
      Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im]
  rw [← LinearMap.det_toMatrix basisOneI, hM, Matrix.det_fin_two_of,
    Complex.sq_norm, Complex.normSq_apply]
  ring

/-- If (u=z+b/z+O(R^{-3})) on the circle of radius (R), the linear correction
(u-(b/R^2)\bar u) lies within distance (O(R^{-3})) of that circle. -/
theorem norm_corrected_outer_le {R C : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C)
    {z b u : ℂ} (hz : ‖z‖ = R) (hu : ‖u - z - b / z‖ ≤ C / R ^ 3) :
    ‖ellipseCorrection (b / (R : ℂ) ^ 2) u‖ ≤
      R + (C + ‖b‖ * (‖b‖ + C)) / R ^ 3 := by
  have hRp : 0 < R := by linarith
  have hRc : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hRp.ne'
  have hz0 : z ≠ 0 := by intro e; rw [e, norm_zero] at hz; linarith
  let e := u - z - b / z
  let c := b / (R : ℂ) ^ 2
  have hu' : u = z + (b / z + e) := by dsimp [e]; ring
  have hs : c * conj z = b / z := by
    have hm := Complex.mul_conj' z
    rw [hz] at hm
    dsimp [c]
    field_simp [hRc, hz0]
    linear_combination b * hm
  have hform : ellipseCorrection c u = z + e - c * conj (b / z + e) := by
    rw [ellipseCorrection_apply, hu', map_add, mul_add, hs]
    ring
  have he : ‖e‖ ≤ C / R ^ 3 := hu
  have hle : C / R ^ 3 ≤ C / R := by
    apply div_le_div_of_nonneg_left hC hRp
    calc R = R * 1 := (mul_one R).symm
      _ ≤ R * R ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hRp.le
      _ = R ^ 3 := by ring
  have hsum : ‖b / z + e‖ ≤ (‖b‖ + C) / R := by
    calc
      _ ≤ ‖b / z‖ + ‖e‖ := norm_add_le _ _
      _ ≤ ‖b‖ / R + C / R := by rw [norm_div, hz]; exact add_le_add_right (he.trans hle) _
      _ = _ := (add_div _ _ _).symm
  have hcn : ‖c‖ = ‖b‖ / R ^ 2 := by
    simp [c, norm_pow, Real.norm_of_nonneg hRp.le]
  change ‖ellipseCorrection c u‖ ≤ _
  rw [hform]
  calc
    _ ≤ ‖z + e‖ + ‖c * conj (b / z + e)‖ := norm_sub_le _ _
    _ ≤ (R + C / R ^ 3) + (‖b‖ / R ^ 2) * ((‖b‖ + C) / R) := by
      rw [norm_mul, Complex.norm_conj, hcn]
      exact add_le_add ((norm_add_le _ _).trans (add_le_add hz.le he))
        (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by field_simp; ring

/-- The real Jacobian of multiplication by a complex scalar is its squared norm. -/
theorem det_complex_lmul (c : ℂ) : LinearMap.det (Algebra.lmul ℝ ℂ c) = ‖c‖ ^ 2 := by
  have hM : LinearMap.toMatrix basisOneI basisOneI (Algebra.lmul ℝ ℂ c) =
      !![c.re, -c.im; c.im, c.re] := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
      coe_basisOneI, coe_basisOneI_repr, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [Complex.mul_re, Complex.mul_im]
  rw [← LinearMap.det_toMatrix basisOneI, hM, Matrix.det_fin_two_of,
    Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Change of variables for a holomorphic injection, expressed through its complex
derivative and plane Lebesgue measure. -/
theorem volume_image_eq_lintegral {f : ℂ → ℂ} {U S : Set ℂ}
    (hU : IsOpen U) (hd : DifferentiableOn ℂ f U) (hS : MeasurableSet S)
    (hSU : S ⊆ U) (hi : InjOn f S) :
    volume (f '' S) = ∫⁻ z in S, ENNReal.ofReal (‖deriv f z‖ ^ 2) := by
  let L : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    LinearMap.toContinuousLinearMap (Algebra.lmul ℝ ℂ (deriv f z) : ℂ →ₗ[ℝ] ℂ)
  have hder : ∀ z ∈ S, HasFDerivWithinAt f (L z) S z := by
    intro z hz
    have hf := (hd.differentiableAt (hU.mem_nhds (hSU hz))).hasDerivAt.hasFDerivAt
    have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ = L z := by
      ext w
      change w * deriv f z = deriv f z * w
      exact mul_comm _ _
    exact (heq ▸ hf.restrictScalars ℝ).hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hS hder hi]
  congr with z
  change ENNReal.ofReal |LinearMap.det (Algebra.lmul ℝ ℂ (deriv f z))| = _
  rw [det_complex_lmul, abs_of_nonneg (sq_nonneg _)]

/-- A continuous map with open interior image attains its maximum norm on the frontier
of a compact set. -/
theorem norm_le_of_frontier {S : Set ℂ} {f : ℂ → ℂ} {C : ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (ho : IsOpen (f '' interior S))
    (hb : ∀ z ∈ frontier S, ‖f z‖ ≤ C) {z : ℂ} (hz : z ∈ S) : ‖f z‖ ≤ C := by
  obtain ⟨w, hw, hmax⟩ := hS.exists_isMaxOn ⟨z, hz⟩ hf.norm
  have hwb : w ∈ frontier S := by
    by_contra h
    have hwi : w ∈ interior S := by
      rw [frontier, hS.isClosed.closure_eq] at h
      exact not_not.mp fun hn => h ⟨hw, hn⟩
    have hsub : f '' interior S ⊆ closedBall 0 ‖f w‖ := by
      rintro _ ⟨u, hu, rfl⟩
      exact mem_closedBall_zero_iff.mpr (hmax (interior_subset hu))
    have hball : f w ∈ interior (closedBall 0 ‖f w‖) :=
      interior_maximal hsub ho (mem_image_of_mem _ hwi)
    rw [interior_closedBall', mem_ball_zero_iff] at hball
    exact (lt_irrefl _ hball)
  exact (hmax hz).trans (hb w hwb)

end IGBlueprint.Lib.KoebeArea
