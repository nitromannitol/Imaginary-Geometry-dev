import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N7_3ActiveStep

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric

/-- Integration of a bounded test against a conditional law. -/
theorem GivenIntegral {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (hg : Given P F G K)
    {u : X × Y → ℝ} (hu : Measurable u) {C : ℝ} (hb : ∀ p, |u p| ≤ C) :
    (∫ ω, u (F ω,G ω) ∂P) = ∫ ω, (∫ y, u (F ω,y) ∂K (F ω)) ∂P := by
  obtain ⟨κ, hκ, hκK, hjoint⟩ := N1_1.map_pair_eq_compProd hg
  haveI := hκ
  have hF := hg.1
  have hFG : AEMeasurable (fun ω => (F ω, G ω)) P := hF.prodMk hg.2.1
  have hint : Integrable u (P.map F ⊗ₘ κ) := Integrable.of_bound hu.aestronglyMeasurable C
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hb p)
  have h1 : ∫ ω, u (F ω, G ω) ∂P = ∫ x, ∫ y, u (x,y) ∂κ x ∂P.map F := by
    rw [← integral_map hFG hu.aestronglyMeasurable, hjoint, Measure.integral_compProd hint]
  have h2 : ∫ x, ∫ y, u (x,y) ∂κ x ∂P.map F = ∫ ω, ∫ y, u (F ω, y) ∂κ (F ω) ∂P :=
    integral_map hF (hu.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable
  rw [h1, h2]
  refine integral_congr_ae ?_
  filter_upwards [ae_of_ae_map hF hκK] with ω h
  rw [h]

end IGBlueprint.Lib.N8_1StageAlign
