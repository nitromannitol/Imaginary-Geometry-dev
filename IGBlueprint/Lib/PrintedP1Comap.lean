import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N22_1FinMeas

/-!
# A conditional Gaussian law carried back along a map

`greenGiven_map` carries a conditional law to the image of the sample space. This is the other
direction: a conditional law on the image gives one on the source, for the record, the field, the
mean and the open set read through the map.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N22_1Fin

theorem greenGiven_comap {U : Window} {Ω Ω' H : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace H] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → Ω'} (hf : Measurable f)
    {F' : Ω' → H} (hF' : AEMeasurable F' (P.map f)) {h' M' : Ω' → Fld U} (hh' : Measurable h')
    {A' : Ω' → Set ℂ} (hG : GreenGiven (P.map f) (readSigma (P.map f) F') h' M' A') :
    GreenGiven P (readSigma P fun x => F' (f x)) (fun x => h' (f x)) (fun x => M' (f x))
      (fun x => A' (f x)) := by
  obtain ⟨hM, hMk, hMc⟩ := hG
  have hpull : ∀ s, MeasurableSet[readSigma (P.map f) F'] s →
      MeasurableSet[readSigma P fun x => F' (f x)] (f ⁻¹' s) := by
    intro s hs
    obtain ⟨hsm, C, hC, hsC⟩ := mem_readSigma.1 hs
    refine mem_readSigma.2 ⟨hf hsm, C, hC, ?_⟩
    filter_upwards [ae_of_ae_map hf.aemeasurable hsC] with x h
    exact h
  refine ⟨hM.comp_measurable hf, fun B hB => ?_, fun φ => ?_⟩
  · obtain ⟨S, hS, hSB⟩ := hMk B hB
    exact ⟨f ⁻¹' S, hpull S hS, ae_of_ae_map hf.aemeasurable hSB⟩
  · have hm : readSigma P (fun x => F' (f x)) ≤ ‹MeasurableSpace Ω› := IGBlueprint.Lib.N21_3.readSigma_le P _
    have hm' : readSigma (P.map f) F' ≤ ‹MeasurableSpace Ω'› := IGBlueprint.Lib.N21_3.readSigma_le _ F'
    set g : Ω' → ℂ := (P.map f)[fun y => cis (h' y φ)|readSigma (P.map f) F'] with hg
    have hgm : StronglyMeasurable[readSigma (P.map f) F'] g := stronglyMeasurable_condExp
    have hgi : Integrable g (P.map f) := integrable_condExp
    have hgas : AEStronglyMeasurable g (P.map f) := hgi.aestronglyMeasurable
    have hh : Measurable fun x => h' (f x) := hh'.comp hf
    have key : (fun x => g (f x)) =ᵐ[P]
        P[fun x => cis (h' (f x) φ)|readSigma P fun x => F' (f x)] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_test hh φ)
        (fun s _ _ => ((integrable_map_measure hgas hf.aemeasurable).1 hgi).integrableOn)
        (fun s hs _ => ?_) ?_
      · obtain ⟨-, C, hC, hsC⟩ := mem_readSigma.1 hs
        set t : Set Ω' := hF'.mk F' ⁻¹' C with ht
        have htm : MeasurableSet t := hF'.measurable_mk hC
        have htG : MeasurableSet[readSigma (P.map f) F'] t := by
          refine mem_readSigma.2 ⟨htm, C, hC, ?_⟩
          filter_upwards [hF'.ae_eq_mk] with y hy
          show hF'.mk F' y ∈ C ↔ F' y ∈ C
          rw [hy]
        have hst : s =ᵐ[P] f ⁻¹' t := by
          refine eventuallyEq_set.2 ?_
          filter_upwards [hsC, ae_of_ae_map hf.aemeasurable hF'.ae_eq_mk] with x h1 h2
          show x ∈ s ↔ hF'.mk F' (f x) ∈ C
          rw [← h2]
          exact h1
        rw [setIntegral_congr_set hst, setIntegral_congr_set hst,
          ← setIntegral_map htm hgas hf.aemeasurable,
          ← setIntegral_map htm (measurable_test hh' φ).aestronglyMeasurable hf.aemeasurable]
        exact setIntegral_condExp hm' (integrable_test hh' φ) htG
      · refine ⟨fun x => g (f x), ?_, EventuallyEq.rfl⟩
        refine Measurable.stronglyMeasurable fun B hB => ?_
        exact hpull _ (hgm.measurable hB)
    exact key.symm.trans (ae_of_ae_map hf.aemeasurable (hMc φ))

end IGBlueprint.PrintedIV
