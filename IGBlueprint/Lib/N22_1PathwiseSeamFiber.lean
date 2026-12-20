import IGBlueprint.Lib.N22_1CandidateFiber

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A pathwise certificate suffices for the normalized seam kernel.
Neither the certificate nor its target measure need be a measurable
choice, since the actual normalized kernel is constructed from the
given retained-field disintegration. -/
theorem candidate_fiber_of_pathwise_seam {Ω H X Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [SigmaFinite P] {R : Ω→H} {F : Ω→X}
    (hR : Measurable R) (hF : Measurable F) [SigmaFinite (P.map R)]
    {K : Kernel H X} [IsMarkovKernel K] (hK : Given P R F K)
    {G : Y→X} (hG : Measurable G) (L : Kernel X Y) [IsMarkovKernel L]
    {d : X→ℝ≥0∞} (hd : Measurable d)
    (S : Ω→Measure Y→Prop)
    (hSeam : ∀ᵐ x∂P,∃ Q : Measure Y,IsProbabilityMeasure Q ∧ Given Q G id L ∧
      S x Q ∧ ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ (K (R x)).withDensity d=c • Q.map G) :
    let T := P.withDensity (d∘F)
    let J := T ⊗ₘ L.comap F hF
    ∃ N : Kernel H Y,∃ _ : IsMarkovKernel N,
      Given J (R∘Prod.fst) Prod.snd N ∧
      (∀ᵐ x∂P,S x (N (R x))) ∧ SigmaFinite (J.map (R∘Prod.fst)) := by
  intro T J
  let c (z : H) := ∫⁻ y,d y∂K z
  have hcM : Measurable c := hd.lintegral_kernel
  have hcEq : ∀ᵐ x∂P,∃ Q : Measure Y,IsProbabilityMeasure Q ∧ Given Q G id L ∧
      S x Q ∧ c (R x)≠0 ∧ c (R x)≠∞ ∧ (K (R x)).withDensity d=c (R x) • Q.map G := by
    filter_upwards [hSeam] with x hx
    obtain ⟨Q,hQ,hL,hS,k,hk0,hkt,hk⟩ := hx
    letI := hQ
    haveI : IsProbabilityMeasure (Q.map G) := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 hQ
    have he := congrArg (fun M : Measure X=>M univ) hk
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one] at he
    change c (R x)=k at he
    exact ⟨Q,hQ,hL,hS,he.symm ▸ hk0,he.symm ▸ hkt,he.symm ▸ hk⟩
  have hcx : ∀ᵐ x∂P,c (R x)≠0 ∧ c (R x)≠∞ := by
    filter_upwards [hcEq] with x hx
    obtain ⟨Q,hQ,hL,hS,hc0,hct,hEq⟩ := hx
    exact ⟨hc0,hct⟩
  have hc : ∀ᵐ z∂P.map R,c z≠0 ∧ c z≠∞ :=
    (ae_map_iff hR.aemeasurable ((measurableSet_eq_fun hcM measurable_const).compl.inter
      (measurableSet_eq_fun hcM measurable_const).compl)).2 hcx
  obtain ⟨K',hK',hT,hG',hEq⟩ := given_intensity_tilt_ae hR hF hK hd hc
  letI := hK'
  obtain ⟨hJR,hJ,hJfin⟩ := conditional_transfer_of_seam hR hF K K' hK L hd hcM hEq
    (hc.mono fun _ hz=>hz.2) (hc.mono fun _ hz=>hz.1)
  refine ⟨L ∘ₖ K',inferInstance,hJ,?_,hJfin⟩
  filter_upwards [hcEq,ae_of_ae_map hR.aemeasurable hEq] with x hx he
  obtain ⟨Q,hQ,hL,hS,hc0,hct,hSeam⟩ := hx
  have hSame : K' (R x)=Q.map G := by
    change (K (R x)).withDensity d=c (R x) • K' (R x) at he
    have hh := congrArg (fun M : Measure X=>(c (R x))⁻¹ • M) (he.symm.trans hSeam)
    simpa only [smul_smul,ENNReal.inv_mul_cancel hc0 hct,one_smul] using hh
  have hFull : (L ∘ₖ K') (R x)=Q := by
    rw [Kernel.comp_apply,hSame]
    ext B hB
    have h := hL.2.2.2.2 univ B MeasurableSet.univ hB
    simp only [mem_univ,true_and,id_eq,preimage_univ,Measure.restrict_univ] at h
    rw [Measure.bind_apply hB L.measurable.aemeasurable,lintegral_map (L.measurable_coe hB) hG]
    exact h.symm
  rwa [hFull]

end IGBlueprint.Lib.N22_1
