import IGBlueprint.Lib.N21_2CutCoupling

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint

theorem given_pullback {Ω X A B : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace B] [Nonempty B] {P : Measure Ω} [IsFiniteMeasure P]
    {U : Ω→X} (hU : AEMeasurable U P) {F : X→A} {G : X→B}
    (K : Kernel A B) [IsMarkovKernel K] (h : Given (P.map U) F G K) :
    Given P (F ∘ U) (G ∘ U) K := by
  obtain ⟨κ,hκ,hκK,hFG⟩ := N1_1.map_pair_eq_compProd h
  letI := hκ
  have hm : (P.map U).map (fun x=>(F x,G x))=((P.map U).map F) ⊗ₘ K := by
    rw [hFG,Measure.compProd_congr hκK]
  rw [AEMeasurable.map_map_of_aemeasurable (h.1.prodMk h.2.1) hU,
    AEMeasurable.map_map_of_aemeasurable h.1 hU] at hm
  exact given_of_compProd_ae (h.1.comp_aemeasurable hU) (h.2.1.comp_aemeasurable hU) K hm

end IGBlueprint.Lib.N21_2
