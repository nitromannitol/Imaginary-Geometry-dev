import IGBlueprint.Lib.N28_3BoundaryFourier
import IGBlueprint.Lib.N28_3UniformSobolev

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff Real
open LQGMetric InteractingSLE.Sobolev

namespace IGBlueprint.Lib.N28_3
open IGBlueprint

/-- The transverse rescalings of a zero-boundary half-plane GFF vanish
almost surely in the localized negative H² norm. The cutoff is any
nonnegative normalized product of smooth spatial and vertical bumps. -/
theorem ae_transverse_negSobolev_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → HField} (hg : IsZeroBoundaryGFF hWin g P)
    {ψ η : ℝ → ℝ} (hψc : Continuous ψ) (hηc : Continuous η)
    (hψ : ∀ x, 0 ≤ ψ x) (hη : ∀ y, 0 ≤ η y)
    (hψmass : ∫ x, ψ x = 1) (hηmass : ∫ y, η y = 1)
    {M L : ℝ} (hM : ∀ x, ψ x ≤ M) (hL : 0 < L)
    (hηsupp : ∀ y, η y ≠ 0 → 0 < y ∧ y ≤ L)
    (ζ : HTest) (hζ : ∀ z, ζ z = ψ z.re*η z.im) :
    ∀ᵐ sample ∂P, Tendsto (fun n => negSobolevSq 2
      (transverseRescale ((2 : ℝ)^n) (by positivity) (g sample)) ζ) atTop (𝓝 0) := by
  let d := fun n : ℕ => (2 : ℝ)^n
  let hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  let T := fun n sample => transverseRescale (d n) (hd n) (g sample)
  have hT (n : ℕ) : Measurable (T n) := (measurable_transverseRescale _ _).comp hg.measurable
  have hM0 : 0 ≤ M := (hψ 0).trans (hM 0)
  let a := fun n : ℕ => ENNReal.ofReal (4*π*L*M*((1/2 : ℝ)^n))
  have ha : (∑' n, a n) ≠ ⊤ := by
    refine ENNReal.tsum_coe_ne_top_iff_summable_coe.2 ?_
    have hs : Summable (fun n : ℕ => 4*π*L*M*((1/2 : ℝ)^n)) :=
      (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)).mul_left _
    simpa only [Real.coe_toNNReal',max_eq_left (by positivity : 0 ≤ 4*π*L*M*((1/2 : ℝ)^(_ : ℕ)))] using hs
  refine ae_negSobolev_zero_of_summable_fourier T hT ζ a ha ?_
  intro n ξ
  let A := verticalScale (d n) (hd n).ne'
  let hA : ∀ z, A z ∈ points hWin ↔ z ∈ points hWin := fun z => by
    change 0 < (verticalScale (d n) (hd n).ne' z).im ↔ 0 < z.im
    rw [verticalScale_im]
    exact mul_pos_iff_of_pos_left (hd n)
  let C := halfPlaneComp A hA
  let φc := d n • C (cosTest ζ ξ)
  let φs := d n • C (sinTest ζ ξ)
  have hTc (sample : Ω) : T n sample (cosTest ζ ξ) = g sample φc := by
    change (d n)*g sample (C (cosTest ζ ξ)) = g sample (d n • C (cosTest ζ ξ))
    rw [map_smul,smul_eq_mul]
  have hTs (sample : Ω) : T n sample (sinTest ζ ξ) = g sample φs := by
    change (d n)*g sample (C (sinTest ζ ξ)) = g sample (d n • C (sinTest ζ ξ))
    rw [map_smul,smul_eq_mul]
  have hv := transverse_fourier_variance hψc hηc hψ hη hψmass hηmass hM hL hηsupp ζ hζ (d n) (hd n) ξ
  have hv' : greenCov (points hWin) φc φc ≤ 2*π*(L/(d n))*M ∧
      greenCov (points hWin) φs φs ≤ 2*π*(L/(d n))*M := hv
  have hci := integrable_sq_apply hg φc
  have hsi := integrable_sq_apply hg φs
  simp_rw [fourierSq,hTc,hTs]
  have hi : Integrable (fun sample => g sample φc ^ 2 + g sample φs ^ 2) P := hci.add hsi
  have hadd : (∫ sample, g sample φc ^ 2 + g sample φs ^ 2 ∂P) =
      (∫ sample, g sample φc ^ 2 ∂P)+(∫ sample, g sample φs ^ 2 ∂P) := integral_add hci hsi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity),
    hadd,integral_sq_eq_zeroGFFTestCov hg,integral_sq_eq_zeroGFFTestCov hg]
  refine ENNReal.ofReal_le_ofReal ?_
  change greenCov (points hWin) φc φc+greenCov (points hWin) φs φs ≤ 4*π*L*M*((1/2 : ℝ)^n)
  have hdinv : (d n)⁻¹ = (1/2 : ℝ)^n := by
    dsimp [d]
    rw [← inv_pow,show (2 : ℝ)⁻¹ = 1/2 by norm_num]
  calc _ ≤ 2*π*(L/(d n))*M+2*π*(L/(d n))*M := add_le_add hv'.1 hv'.2
    _ = _ := by rw [div_eq_mul_inv,hdinv]; ring

end IGBlueprint.Lib.N28_3
