import IGBlueprint.Lib.N22_1GreenPush
import IGBlueprint.Lib.N21_2ConditionalGaussian

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 LQGMetric

/-- A real Gaussian output kernel with one Borel distributional mean
reader implies the frozen full tested conditional-character identity. -/
theorem greenGiven_of_gaussian_given {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {U : Window} {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω→H}
    {F : Ω→Fld U} {K : Kernel H (Fld U)} [IsMarkovKernel K]
    (hK : Given P R F K) {M : H→Fld U} (hM : Measurable M)
    {A : Ω→Set ℂ}
    (hG : ∀ φ : Test U,∀ᵐ x∂P,(K (R x)).map (fun T=>T φ)=
      gaussianReal (M (R x) φ) (greenCov (A x) φ φ).toNNReal)
    (hV : ∀ φ : Test U,∀ᵐ x∂P,0≤greenCov (A x) φ φ) :
    GreenGiven P (readSigma P R) F (M∘R) A := by
  have hMm : AEMeasurable (M∘R) P := hM.comp_aemeasurable hK.1
  refine ⟨hMm,?_,?_⟩
  · intro B hB
    let N := hMm.mk (M∘R)
    have hNm : Measurable N := hMm.measurable_mk
    have hRead : Measurable[readSigma P R] N := by
      intro D hD
      exact MeasurableSpace.measurableSet_generateFrom ⟨hNm hD,R ⁻¹' (M ⁻¹' D),
        ⟨_,hM hD,rfl⟩,by filter_upwards [hMm.ae_eq_mk] with x hx;simpa [N,←hx]⟩
    exact ⟨N ⁻¹' B,hRead hB,by
      filter_upwards [hMm.ae_eq_mk] with x hx
      change M (R x)=N x at hx
      change M (R x)∈B↔N x∈B
      rw [hx]⟩
  · intro φ
    let f (T : Fld U) := cis (T φ)
    have hf : Measurable f := continuous_cis.measurable.comp (measurable_distOn_apply _)
    refine (condExp_readSigma_given_ae hK hf (fun _=>(norm_cis _).le)).trans ?_
    filter_upwards [hG φ,hV φ] with x hx hv
    change (∫ T,cis (T φ)∂K (R x))=charGaussian (M (R x) φ) (greenCov (A x) φ φ)
    rw [←integral_map (measurable_distOn_apply φ).aemeasurable continuous_cis.measurable.aestronglyMeasurable,hx]
    have h := charFun_gaussianReal (μ:=M (R x) φ) (v:=(greenCov (A x) φ φ).toNNReal) 1
    rw [charFun_apply_real] at h
    simp at h
    rw [max_eq_left hv] at h
    simpa [cis,charGaussian,mul_comm Complex.I] using h

end IGBlueprint.Lib.N22_1
