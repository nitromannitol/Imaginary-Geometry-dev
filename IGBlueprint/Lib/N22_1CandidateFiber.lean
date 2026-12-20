import IGBlueprint.Lib.N22_1ConditionalTransfer
import IGBlueprint.Lib.N22_1TiltKernelAe

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Deterministic seam certificates may specify the target Gaussian law
separately at each history. Normalization of the actual tilted kernel
supplies measurability automatically, and the proper exterior kernel
recovers the full target law. -/
theorem candidate_fiber_of_seam {Ω H X Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [SigmaFinite P] {R : Ω→H} {F : Ω→X}
    (hR : Measurable R) (hF : Measurable F) [SigmaFinite (P.map R)]
    {K : Kernel H X} [IsMarkovKernel K] (hK : Given P R F K)
    {G : Y→X} (hG : Measurable G) (L : Kernel X Y) [IsMarkovKernel L]
    {d : X→ℝ≥0∞} (hd : Measurable d)
    (Q : H→Measure Y)
    (hSeam : ∀ᵐ z∂P.map R,IsProbabilityMeasure (Q z) ∧ Given (Q z) G id L ∧
      ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ (K z).withDensity d=c • (Q z).map G) :
    let T := P.withDensity (d∘F)
    let J := T ⊗ₘ L.comap F hF
    ∃ N : Kernel H Y,∃ _ : IsMarkovKernel N,
      Given J (R∘Prod.fst) Prod.snd N ∧
      ∀ᵐ z∂J.map (R∘Prod.fst),N z=Q z := by
  intro T J
  let c (z : H) := ∫⁻ y,d y∂K z
  have hcM : Measurable c := hd.lintegral_kernel
  have hcEq : ∀ᵐ z∂P.map R,IsProbabilityMeasure (Q z) ∧ Given (Q z) G id L ∧
      c z≠0 ∧ c z≠∞ ∧ (K z).withDensity d=c z • (Q z).map G := by
    filter_upwards [hSeam] with z hz
    obtain ⟨hQ,hL,k,hk0,hkt,hk⟩ := hz
    letI := hQ
    haveI : IsProbabilityMeasure ((Q z).map G) := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 hQ
    have he := congrArg (fun M : Measure X=>M univ) hk
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one] at he
    change c z=k at he
    exact ⟨hQ,hL,he.symm ▸ hk0,he.symm ▸ hkt,he.symm ▸ hk⟩
  have hc : ∀ᵐ z∂P.map R,c z≠0 ∧ c z≠∞ := hcEq.mono fun z hz=>⟨hz.2.2.1,hz.2.2.2.1⟩
  obtain ⟨K',hK',hT,hG',hEq⟩ := given_intensity_tilt_ae hR hF hK hd hc
  letI := hK'
  have ⟨hJR,hJ,hJfin⟩ := conditional_transfer_of_seam hR hF K K' hK L hd hcM hEq
    (hc.mono fun _ hz=>hz.2) (hc.mono fun _ hz=>hz.1)
  refine ⟨L ∘ₖ K',inferInstance,hJ,?_⟩
  rw [hJR]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [hcEq,hEq] with z hz he
  obtain ⟨hQ,hL,hc0,hct,hSeam⟩ := hz
  have hSame : K' z=(Q z).map G := by
    change (K z).withDensity d=c z • K' z at he
    have hh := congrArg (fun M : Measure X=>(c z)⁻¹ • M) (he.symm.trans hSeam)
    simpa only [smul_smul,ENNReal.inv_mul_cancel hc0 hct,one_smul] using hh
  rw [Kernel.comp_apply,hSame]
  ext B hB
  have h := hL.2.2.2.2 univ B MeasurableSet.univ hB
  simp only [mem_univ,true_and,id_eq,preimage_univ,Measure.restrict_univ] at h
  rw [Measure.bind_apply hB L.measurable.aemeasurable,lintegral_map (L.measurable_coe hB) hG]
  exact h.symm

end IGBlueprint.Lib.N22_1
