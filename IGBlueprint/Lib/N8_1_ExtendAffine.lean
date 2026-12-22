import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N6_5Dilate
import IGBlueprint.Lib.N7_3GeomTermPiece
import IGBlueprint.Lib.N7_3GeomTermConnect
import IGBlueprint.Lib.N8_1_FullChart
import IGBlueprint.Lib.N8_1_AffineOnto
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N1_1LiftChart
/-! 8.1/65: an affine identity in the upper half plane extends to its closure. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
theorem ExtendAffine {s : Side} {C : Curve} (hc : Free8 s C) {F : SphereMap}
    (hf : ContinuousOn F (closure half)) (hn : ∀ z ∈ QuantumZipper.H, F (pt z) ≠ pole)
    {l y : ℝ} (hl : 0 < l)
    (he : ∀ z ∈ QuantumZipper.H, localCoord (inc8 s C) z =
      localCoord F ((l : ℂ) * z + (y : ℂ))) :
    Affine8 s C F := by
  refine ⟨hf, l, y, hl, ?_⟩
  have hF := FullChart hc
  have hcont : ContinuousOn (F ∘ aff8 l y) (closure half) :=
    hf.comp (continuous_aff8 hl y).continuousOn (mapsTo_aff8 hl y)
  have hhalf : EqOn (inc8 s C) (F ∘ aff8 l y) half := by
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 ≤ z.im := le_of_lt hz
    have h1 : inc8 s C (pt z) ≠ pole := fun h => by
      have := hF.2.1 (N1_1.pt_mem_cl hz0) N1_1.pole_mem_closure_half (h.trans hF.2.2.2.2.1.symm)
      exact OnePoint.coe_ne_infty z this
    have h2 : F (pt ((l : ℂ) * z + (y : ℂ))) ≠ pole := by
      refine hn _ ?_
      show 0 < ((l : ℂ) * z + (y : ℂ)).im
      simpa using mul_pos hl hz
    have h3 := congrArg pt (he z hz)
    unfold localCoord at h3
    simp only [Function.comp_apply] at h3
    rw [N17_2Chart.pt_value h1, N17_2Chart.pt_value h2] at h3
    rw [Function.comp_apply, aff8_pt]
    exact h3
  exact hhalf.of_subset_closure hF.1 hcont subset_closure Subset.rfl

end IGBlueprint.Lib.N8_1StageAlign
