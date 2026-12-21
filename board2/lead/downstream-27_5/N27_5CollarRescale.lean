import IGBlueprint.Lib.N28_3BoundaryUniform
import IGBlueprint.Lib.N29_1BankCovTransport

/-! The known simultaneous boundary estimate applies in a genuinely
local slit collar. Rescale distributions only on a fixed smaller
observation window whose preimage lies in the actual original collar.
The Dirichlet variance comparison is made on the same rescaled test. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff Real Distributions
open LQGMetric InteractingSLE.Sobolev

namespace IGBlueprint.Lib.N27_5CollarRescale
open N28_3

/-- Linear precomposition of tests between the two actual windows,
using the strict geometric containment of the preimage. -/
def localCompFun {V U : Window} (A : ℂ≃L[ℝ]ℂ) (hA : A ⁻¹' points V⊆points U)
    (φ : Test V) : Test U where
  toFun := φ∘A
  contDiff' := φ.contDiff.comp A.toContinuousLinearMap.contDiff
  hasCompactSupport' := by
    change IsCompact (tsupport (φ ∘ A.toHomeomorph))
    rw [tsupport_comp_eq_preimage φ A.toHomeomorph]
    exact A.toHomeomorph.isCompact_preimage.2 φ.hasCompactSupport
  tsupport_subset' := by
    rw [show tsupport (φ ∘ A) = A ⁻¹' tsupport φ from tsupport_comp_eq_preimage φ A.toHomeomorph]
    exact fun z hz=>hA (φ.tsupport_subset hz)

def localComp {V U : Window} (A : ℂ≃L[ℝ]ℂ) (hA : A ⁻¹' points V⊆points U) : Test V→L[ℝ]Test U :=
  TestFunction.mkCLM ℝ (localCompFun A hA) (fun _ _=>by ext;rfl) (fun _ _=>by ext;rfl)
    (fun K hK=>by
      have hK' : (linearPreimageCompact A K : Set ℂ)⊆points U := by
        rintro _ ⟨w,hw,rfl⟩
        exact hA (show A (A.symm w)∈points V by simpa only [A.apply_symm_apply] using hK hw)
      have e : localCompFun A hA ∘ TestFunction.ofSupportedIn hK =
          TestFunction.ofSupportedIn hK' ∘ linearCompK A K := by funext φ;ext z;rfl
      rw [e]
      exact (TestFunction.continuous_ofSupportedIn hK').comp (continuous_linearCompK A K))

/-- The actual rescaling with its transverse Jacobian. -/
def localRescale {V U : Window} (d : ℝ) (hd : 0<d)
    (hA : (verticalScale d hd.ne') ⁻¹' points V⊆points U) (g : Fld U) : Fld V :=
  d • g.comp (localComp (verticalScale d hd.ne') hA)

theorem measurable_localRescale {V U : Window} (d : ℝ) (hd : 0<d)
    (hA : (verticalScale d hd.ne') ⁻¹' points V⊆points U) : Measurable (localRescale d hd hA) := by
  apply N25_2.measurable_fld_iff.2
  intro φ
  exact (measurable_distOn_apply (localComp (verticalScale d hd.ne') hA φ)).const_mul d

/-- The local half-plane comparison gives simultaneous vanishing on a
fixed rescaled compact observation for an actual zero-boundary field
in a smaller slit collar. The same proof works beginning at any
sufficiently small dyadic scale. -/
theorem ae_local_transverse_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Window} (hU : U≤hWin) (hV : V≤hWin) {g : Ω→Fld U}
    (hg : IsZeroBoundaryGFF U g P)
    (N : ℕ) (hGeo : ∀ n : ℕ,(verticalScale ((2:ℝ)^(n+N)) (by positivity)) ⁻¹' points V⊆points U)
    {ψ η : ℝ→ℝ} (hψc : Continuous ψ) (hηc : Continuous η)
    (hψ : ∀ x,0≤ψ x) (hη : ∀ y,0≤η y)
    (hψmass : ∫ x,ψ x=1) (hηmass : ∫ y,η y=1)
    {M L : ℝ} (hM : ∀ x,ψ x≤M) (hL : 0<L)
    (hηsupp : ∀ y,η y≠0→0<y ∧ y≤L)
    (ζ : Test V) (hζ : ∀ z,ζ z=ψ z.re*η z.im) :
    ∀ᵐ sample∂P,Tendsto (fun n=>negSobolevSq 2
      (localRescale ((2:ℝ)^(n+N)) (by positivity) (hGeo n) (g sample)) ζ) atTop (𝓝 0) := by
  let d (n : ℕ) := (2:ℝ)^(n+N)
  have hd (n : ℕ) : 0<d n := by dsimp [d];positivity
  let T (n : ℕ) (sample : Ω) := localRescale (d n) (hd n) (hGeo n) (g sample)
  have hTm (n : ℕ) : Measurable (T n) := (measurable_localRescale _ _ _).comp hg.measurable
  have hM0 : 0≤M := (hψ 0).trans (hM 0)
  let a (n : ℕ) := ENNReal.ofReal (4*π*L*M*((1/2:ℝ)^n))
  have ha : (∑' n,a n)≠⊤ := by
    refine ENNReal.tsum_coe_ne_top_iff_summable_coe.2 ?_
    have hs : Summable (fun n : ℕ=>4*π*L*M*((1/2:ℝ)^n)) :=
      (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).mul_left _
    simpa only [Real.coe_toNNReal',max_eq_left (by positivity : 0≤4*π*L*M*((1/2:ℝ)^(_ : ℕ)))] using hs
  refine ae_negSobolev_zero_of_summable_fourier T hTm ζ a ha ?_
  intro n ξ
  let A := verticalScale (d n) (hd n).ne'
  let C := localComp A (hGeo n)
  let ψc := d n • C (cosTest ζ ξ)
  let ψs := d n • C (sinTest ζ ξ)
  let ζH : HTest := ⟨ζ,ζ.contDiff,ζ.hasCompactSupport,ζ.tsupport_subset.trans hV⟩
  let hA : ∀ z,A z∈points hWin↔z∈points hWin := fun z=>by
    change 0<(verticalScale (d n) (hd n).ne' z).im↔0<z.im
    rw [verticalScale_im]
    exact mul_pos_iff_of_pos_left (hd n)
  let CH := halfPlaneComp A hA
  let φc := d n • CH (cosTest ζH ξ)
  let φs := d n • CH (sinTest ζH ξ)
  have hζH (z : ℂ) : ζH z=ψ z.re*η z.im := hζ z
  have hcEq : (ψc : ℂ→ℝ)=φc := by funext z; rfl
  have hsEq : (ψs : ℂ→ℝ)=φs := by funext z; rfl
  have hCov := transverse_fourier_variance hψc hηc hψ hη hψmass hηmass hM hL hηsupp ζH hζH (d n) (hd n) ξ
  have hAd : ZBAdmissible U := zbAdmissible_of_subset_H hU
  have hHd : ZBAdmissible hWin := zbAdmissible_of_subset_H subset_rfl
  have hv₁ := (zeroGFFTestCov_self_mono hU hAd hHd ψc φc hcEq.symm).trans hCov.1
  have hv₂ := (zeroGFFTestCov_self_mono hU hAd hHd ψs φs hsEq.symm).trans hCov.2
  have hTc (sample : Ω) : T n sample (cosTest ζ ξ)=g sample ψc := by
    change d n*g sample (C (cosTest ζ ξ))=g sample (d n • C (cosTest ζ ξ))
    rw [map_smul,smul_eq_mul]
  have hTs (sample : Ω) : T n sample (sinTest ζ ξ)=g sample ψs := by
    change d n*g sample (C (sinTest ζ ξ))=g sample (d n • C (sinTest ζ ξ))
    rw [map_smul,smul_eq_mul]
  have hci := integrable_sq_apply hg ψc
  have hsi := integrable_sq_apply hg ψs
  simp_rw [fourierSq,hTc,hTs]
  have hI : Integrable (fun sample=>g sample ψc^2+g sample ψs^2) P := hci.add hsi
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _=>by positivity),
    integral_add hci hsi,integral_sq_eq_zeroGFFTestCov hg,integral_sq_eq_zeroGFFTestCov hg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdInv : (d n)⁻¹≤(1/2:ℝ)^n := by
    dsimp [d]
    rw [←inv_pow,show (2:ℝ)⁻¹=1/2 by norm_num,pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  change greenCov (points U) ψc ψc+greenCov (points U) ψs ψs≤4*π*L*M*((1/2:ℝ)^n)
  calc _≤2*π*(L/d n)*M+2*π*(L/d n)*M := add_le_add hv₁ hv₂
    _=4*π*L*M*(d n)⁻¹ := by rw [div_eq_mul_inv];ring
    _≤_ := mul_le_mul_of_nonneg_left hdInv (by positivity)

end IGBlueprint.Lib.N27_5CollarRescale

#print axioms IGBlueprint.Lib.N27_5CollarRescale.measurable_localRescale
#print axioms IGBlueprint.Lib.N27_5CollarRescale.ae_local_transverse_zero
