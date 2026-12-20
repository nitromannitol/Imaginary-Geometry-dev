import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N22_1ResampleKernel
import IGBlueprint.Lib.N22_1KnownTilt

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- The deterministic seam identity at almost every marked history
identifies the actual resampled conditional law. The target
conditional measure can be specified on each sample, with
measurability recovered from the actual normalized kernel. -/
theorem conditional_transfer_of_seam {Ω H X Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [SigmaFinite P] {R : Ω→H} {F : Ω→X}
    (hR : Measurable R) (hF : Measurable F) [SigmaFinite (P.map R)]
    (K K' : Kernel H X) [IsMarkovKernel K] [IsMarkovKernel K']
    (hK : Given P R F K)
    (L : Kernel X Y) [IsMarkovKernel L]
    {d : X→ℝ≥0∞} (hd : Measurable d)
    {c : H→ℝ≥0∞} (hc : Measurable c)
    (hseam : ∀ᵐ z∂P.map R,(K z).withDensity d=c z • K' z)
    (hcfin : ∀ᵐ z∂P.map R,c z≠∞)
    (hcpos : ∀ᵐ z∂P.map R,c z≠0) :
    let T := P.withDensity (d∘F)
    let J := T ⊗ₘ L.comap F hF
    J.map (R∘Prod.fst)=(P.map R).withDensity c ∧
    Given J (R∘Prod.fst) Prod.snd (L ∘ₖ K') ∧
    SigmaFinite (J.map (R∘Prod.fst)) := by
  intro T J
  obtain ⟨hTR,hTF⟩ := given_known_tilt hR hF
    (given_sigmaFinite_pair hR hF hK) hd hc hseam
  have hTfinite : SigmaFinite (T.map R) := by
    rw [show T.map R=(P.map R).withDensity c from hTR]
    exact SigmaFinite.withDensity_of_ne_top hcfin
  letI := hTfinite
  haveI : SigmaFinite T := by
    apply SigmaFinite.of_map _ hR.aemeasurable
    infer_instance
  have hpair := resample_kernel_pair hR hF L (given_sigmaFinite_pair hR hF hTF)
  change J.map (fun x=>(R x.1,x.2))=T.map R ⊗ₘ (L ∘ₖ K') at hpair
  have hJR : J.map (R∘Prod.fst)=T.map R := by
    rw [show J.map (R∘Prod.fst)=(J.map (fun x=>(R x.1,x.2))).map Prod.fst from
      (Measure.map_map measurable_fst ((hR.comp measurable_fst).prodMk measurable_snd)).symm,
      hpair]
    exact Measure.fst_compProd _ _
  refine ⟨hJR.trans hTR,?_,hJR.symm ▸ hTfinite⟩
  refine ⟨(hR.comp measurable_fst).aemeasurable,measurable_snd.aemeasurable,
    (L ∘ₖ K').measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro A B hA hB
  have h := congrArg (fun μ : Measure (H×Y)=>μ (A×ˢ B)) hpair
  rw [Measure.map_apply (show Measurable (fun x : Ω×Y=>(R x.1,x.2)) from (hR.comp measurable_fst).prodMk measurable_snd) (hA.prod hB),
    Measure.compProd_apply_prod hA hB,←hJR,
    setLIntegral_map hA ((L ∘ₖ K').measurable_coe hB) (hR.comp measurable_fst)] at h
  exact h

end IGBlueprint.Lib.N22_1
