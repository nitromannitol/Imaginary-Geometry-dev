import IGBlueprint.Lib.N21_1DiskRecordCov
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N21_3Char

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RMk (Rec)

/-- A Borel stopped-record representative of the mean and covariance,
with the conditional characters on observable events, gives the exact
frozen `GreenGiven` relation. It handles a completed record whose
original map is only almost everywhere measurable. -/
theorem diskGreenGiven_of_record_reads {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {h : Ω → DiskField} (hh : Measurable h)
    {H H₀ : Ω → Rec} (hH₀ : Measurable H₀) (hH : H=ᵐ[P] H₀)
    {M : Rec → DiskField} (hM : Measurable M) {A : Ω → Set ℂ}
    (hCov : ∀ φ : DiskTest, (fun ω => greenCov (A ω) φ φ)=ᵐ[P] fun ω => diskRecordCov φ φ (H₀ ω))
    (hPos : ∀ φ : DiskTest,∀ᵐ ω ∂P,0≤greenCov (A ω) φ φ)
    (hChar : ∀ φ : DiskTest,∀ S : Set Rec,MeasurableSet S →
      ∫ ω in H₀ ⁻¹' S,cis (h ω φ) ∂P=∫ ω in H₀ ⁻¹' S,charGaussian (M (H₀ ω) φ) (greenCov (A ω) φ φ) ∂P) :
    GreenGiven P (readSigma P H) h (M ∘ H₀) A := by
  have hMh := hM.comp hH₀
  have hRead : Measurable[readSigma P H] H₀ := by
    intro S hS
    refine MeasurableSpace.measurableSet_generateFrom ⟨hH₀ hS,H ⁻¹' S,⟨S,hS,rfl⟩,?_⟩
    filter_upwards [hH] with ω hω
    simp [hω]
  have hMRead : Measurable[readSigma P H] (M ∘ H₀) := hM.comp hRead
  refine ⟨hMh.aemeasurable,fun S hS => ⟨_,hMRead hS,ae_of_all _ fun _ => Iff.rfl⟩,fun φ => ?_⟩
  let f (ω : Ω) := cis (h ω φ)
  let g (ω : Ω) := charGaussian (M (H₀ ω) φ) (greenCov (A ω) φ φ)
  let g₀ (ω : Ω) := charGaussian (M (H₀ ω) φ) (diskRecordCov φ φ (H₀ ω))
  have hgm : Measurable[readSigma P H] g₀ := by
    have hc : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian;fun_prop
    exact (hc.measurable.comp (((LQGMetric.measurable_distOn_apply φ).comp hM).prodMk (measurable_diskRecordCov φ φ))).comp hRead
  have hgg : g=ᵐ[P] g₀ := by
    filter_upwards [hCov φ] with ω hω
    exact congrArg (charGaussian (M (H₀ ω) φ)) hω
  have hG : AEStronglyMeasurable[readSigma P H] g P := ⟨g₀,hgm.stronglyMeasurable,hgg⟩
  have hgm' := hgm.mono (IGBlueprint.Lib.N21_3.readSigma_le P H) le_rfl
  have hi : Integrable f P := by
    have hm : Measurable f := by
      unfold f cis
      exact Complex.measurable_exp.comp ((Complex.continuous_ofReal.measurable.comp
        ((LQGMetric.measurable_distOn_apply φ).comp hh)).mul_const _)
    exact Integrable.of_bound (C := 1) hm.aestronglyMeasurable (ae_of_all _ fun ω => by simp [f,norm_cis])
  have hig : Integrable g P := by
    refine Integrable.of_bound (C := 1) ⟨g₀,hgm'.stronglyMeasurable,hgg⟩ ?_
    filter_upwards [hPos φ] with ω hω
    unfold g charGaussian
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.2
    simp [Complex.sub_re,Complex.mul_re]
    linarith
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (IGBlueprint.Lib.N21_3.readSigma_le P H) hi
    (fun s _ _ => hig.integrableOn) (fun s hs _ => ?_) hG
  obtain ⟨R,hR,hEq⟩ := IGBlueprint.Lib.N21_3.known_of_readSigma P H hs
  obtain ⟨S,hS,rfl⟩ := hR
  have he : s=ᵐ[P] H₀ ⁻¹' S := by
    filter_upwards [hEq,hH] with ω h1 h2
    apply propext
    simpa [h2] using h1
  rw [setIntegral_congr_set he,setIntegral_congr_set he]
  exact (hChar φ S hS).symm

end IGBlueprint.Lib.N21_1Pair
