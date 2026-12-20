import IGBlueprint.Lib.N28_3BoundaryRescale

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real ContDiff
open LQGMetric InteractingSLE.Sobolev
open QuantumZipper (zeroSpace zeroGFFTestCov dirichletEnergyOn)

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1

/-- Pointwise domination by a nonnegative test dominates the Dirichlet
variance, also for signed or oscillatory tests. -/
theorem greenCov_le_of_abs_test_le {V : Window} (hV : ZBAdmissible V) {φ ψ : Test V}
    (hψ : ∀ z, 0 ≤ ψ z) (hdom : ∀ z, |φ z| ≤ ψ z) :
    greenCov (points V) φ φ ≤ greenCov (points V) ψ ψ := by
  refine zeroGFFTestCov_le_of_forall hV (zeroGFFTestCov_self_nonneg hV ψ) ?_
  intro f hf
  have hiφ : Integrable (fun z => f z*φ z) :=
    (hf.1.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hiψ : Integrable (fun z => |f z| * ψ z) :=
    (hf.1.continuous.abs.mul ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left
  have h := integral_abs_mul_le hV ψ hψ hf
  have he : |∫ z, f z*φ z| ≤ Real.sqrt (zeroGFFTestCov V ψ ψ) * Real.sqrt (dirichletEnergyOn V f) := by
    calc |∫ z, f z*φ z| ≤ ∫ z, |f z*φ z| := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun z => f z*φ z)
      _ ≤ ∫ z, |f z| * ψ z := integral_mono hiφ.abs hiψ fun z => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hdom z) (abs_nonneg _)
      _ ≤ _ := h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (zeroGFFTestCov_self_nonneg hV ψ),
    Real.sq_sqrt (QuantumZipper.K3.energy_nonneg _ _)] at hsq
  exact hsq

/-- The cosine and sine tests of a transverse rescaling are both
dominated by one nonnegative separated bank test of height L/d. The
same geometric variance bound therefore holds at every frequency. -/
theorem transverse_fourier_variance {ψ η : ℝ → ℝ} (hψc : Continuous ψ) (hηc : Continuous η)
    (hψ : ∀ x, 0 ≤ ψ x) (hη : ∀ y, 0 ≤ η y)
    (hψmass : ∫ x, ψ x = 1) (hηmass : ∫ y, η y = 1)
    {M L : ℝ} (hM : ∀ x, ψ x ≤ M) (hL : 0 < L)
    (hηsupp : ∀ y, η y ≠ 0 → 0 < y ∧ y ≤ L)
    (ζ : HTest) (hζ : ∀ z, ζ z = ψ z.re*η z.im)
    (d : ℝ) (hd : 0 < d) :
    let A := verticalScale d hd.ne'
    let hA : ∀ z, A z ∈ points hWin ↔ z ∈ points hWin := fun z => by
      change 0 < (verticalScale d hd.ne' z).im ↔ 0 < z.im
      rw [verticalScale_im]
      exact mul_pos_iff_of_pos_left hd
    ∀ ξ : ℂ,
      let φc := d • halfPlaneComp A hA (cosTest ζ ξ)
      let φs := d • halfPlaneComp A hA (sinTest ζ ξ)
      greenCov (points hWin) φc φc ≤ 2*π*(L/d)*M ∧
      greenCov (points hWin) φs φs ≤ 2*π*(L/d)*M := by
  intro A hA ξ φc φs
  let Φ := d • halfPlaneComp A hA ζ
  let ηd := fun y => d*η (d*y)
  have hηdc : Continuous ηd := continuous_const.mul (hηc.comp (continuous_const.mul continuous_id))
  have hηd (y : ℝ) : 0 ≤ ηd y := mul_nonneg hd.le (hη _)
  have hηdm : ∫ y, ηd y = 1 := by
    dsimp [ηd]
    rw [integral_const_mul,Measure.integral_comp_mul_left,abs_inv,abs_of_pos hd,hηmass,smul_eq_mul,mul_one,
      mul_inv_cancel₀ hd.ne']
  have hηds (y : ℝ) (hy : ηd y ≠ 0) : 0 < y ∧ y ≤ L/d := by
    have h := hηsupp (d*y) fun hu => hy (by simp [ηd,hu])
    exact ⟨pos_of_mul_pos_right h.1 hd.le,(le_div_iff₀ hd).2 (by simpa only [mul_comm] using h.2)⟩
  have he (z : ℂ) : Φ z = ψ z.re*ηd z.im := by
    change d*ζ (A z) = _
    rw [hζ,show (A z).re = z.re from verticalScale_re d hd.ne' z,
      show (A z).im = d*z.im from verticalScale_im d hd.ne' z]
    dsimp only [ηd]
    ring
  have hvar := (separated_bank_cov_le hψc hηdc hψ hηd hψmass hηdm hM (div_pos hL hd) hηds).2
  have hΦ : greenCov (points hWin) Φ Φ ≤ 2*π*(L/d)*M := by
    change zeroGFFTestCov QuantumZipper.H Φ Φ ≤ _
    rw [show (Φ : ℂ → ℝ) = _ from funext he]
    exact hvar
  have hΦpos (z : ℂ) : 0 ≤ Φ z := by rw [he]; exact mul_nonneg (hψ _) (hηd _)
  have hV : ZBAdmissible hWin := zbAdmissible_of_subset_H subset_rfl
  have hζpos (w : ℂ) : 0 ≤ ζ w := by rw [hζ]; exact mul_nonneg (hψ _) (hη _)
  constructor
  · refine (greenCov_le_of_abs_test_le hV hΦpos (φ := φc) ?_).trans hΦ
    intro z
    change |d * cosTest ζ ξ (A z)| ≤ d*ζ (A z)
    rw [cosTest_apply,abs_mul,abs_of_pos hd,abs_mul,abs_of_nonneg (hζpos (A z))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hζpos (A z)) (Real.abs_cos_le_one _)) hd.le
  · refine (greenCov_le_of_abs_test_le hV hΦpos (φ := φs) ?_).trans hΦ
    intro z
    change |d * sinTest ζ ξ (A z)| ≤ d*ζ (A z)
    rw [sinTest_apply,abs_mul,abs_of_pos hd,abs_mul,abs_of_nonneg (hζpos (A z))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hζpos (A z)) (Real.abs_sin_le_one _)) hd.le

end IGBlueprint.Lib.N28_3
