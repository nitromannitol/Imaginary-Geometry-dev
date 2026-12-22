import IGBlueprint.Lib.N22_1GivenIntensity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- A condition on the actual joint observation is inherited inside
its full disintegration, even for a sigma-finite observation law.
This keeps the stopped history fixed on each conditional fiber. -/
theorem given_fiber_support {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure Ω} {H : Ω→X} {G : Ω→Y}
    (hH : Measurable H) (hG : Measurable G) [SigmaFinite (P.map H)]
    {K : Kernel X Y} [IsMarkovKernel K] (hK : Given P H G K)
    {S : Set (X×Y)} (hS : MeasurableSet S)
    (h : ∀ᵐ x∂P,(H x,G x)∈S) :
    ∀ᵐ y∂P.map H,∀ᵐ z∂K y,(y,z)∈S := by
  have hj := N22_1.given_sigmaFinite_pair hH hG hK
  have he : ∀ᵐ z∂P.map (fun x=>(H x,G x)),z∈S :=
    (ae_map_iff (hH.prodMk hG).aemeasurable hS).2 h
  rw [hj] at he
  exact Measure.ae_ae_of_ae_compProd he

/-- The conditional law of a full coded sample is concentrated on
samples with exactly the observed marked record. -/
theorem given_record_support {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableEq X] {P : Measure Ω} {H : Ω→X} (hH : Measurable H)
    [SigmaFinite (P.map H)] {K : Kernel X Ω} [IsMarkovKernel K]
    (hK : Given P H id K) :
    ∀ᵐ y∂P.map H,∀ᵐ z∂K y,H z=y := by
  apply given_fiber_support hH measurable_id hK
    (S:={q : X×Ω|H q.2=q.1})
    (measurableSet_eq_fun (hH.comp measurable_snd) measurable_fst)
  exact ae_of_all _ fun _=>rfl

end IGBlueprint.Lib.N25_6
