import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N7_3GeomActive
import IGBlueprint.Lib.N7_3GeomConnect
/-! 8.1/58: sections of an almost sure relation along a conditional law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem GivenSections {Ω X Y Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hg : Given P F G K)
    {code : X → Z} {read : Z → X} (hc : Measurable code)
    (hi : ∀ᵐ x ∂P.map F, read (code x) = x)
    {R : X → Y → Prop} (h : ∀ᵐ ω ∂P, R (F ω) (G ω)) :
    ∀ᵐ x ∂P.map F, ∀ᵐ y ∂K x, R x y := by
  obtain ⟨κ, hκ, hae, hpair⟩ := N1_1.map_pair_eq_compProd hg
  have hF : AEMeasurable F P := hg.1
  have hpairm : AEMeasurable (fun ω => (F ω, G ω)) P := hF.prodMk hg.2.1
  let B : X × Y → Z × Y := fun q => (code q.1, q.2)
  have hB : Measurable B := (hc.comp measurable_fst).prodMk measurable_snd
  have h' : ∀ᵐ ω ∂P, R (read (code (F ω))) (G ω) := by
    filter_upwards [h, ae_of_ae_map hF hi] with ω h1 h2
    rwa [h2]
  have hm : ∀ᵐ q ∂P.map (B ∘ fun ω => (F ω, G ω)), R (read q.1) q.2 :=
    N7_3OnePass.ae_map_of_ae (hB.comp_aemeasurable hpairm) (p := fun q => R (read q.1) q.2) h'
  rw [← AEMeasurable.map_map_of_aemeasurable hB.aemeasurable hpairm] at hm
  have hm' : ∀ᵐ q ∂P.map (fun ω => (F ω, G ω)), R (read (code q.1)) q.2 :=
    ae_of_ae_map (p := fun q : Z × Y => R (read q.1) q.2) hB.aemeasurable hm
  rw [hpair] at hm'
  filter_upwards [Measure.ae_ae_of_ae_compProd hm', hi, hae] with x h1 h2 h3
  rw [← h3]
  filter_upwards [h1] with y hy
  rwa [h2] at hy

end IGBlueprint.Lib.N8_1StageAlign
