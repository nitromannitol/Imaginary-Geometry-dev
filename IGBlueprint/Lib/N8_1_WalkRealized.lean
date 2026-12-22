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
import IGBlueprint.Lib.N8_1_BeginRealized
import IGBlueprint.Lib.N8_1_AdvanceWalk
/-! 8.1/63: realization propagates through a walked step. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem WalkRealized {k : ℝ} {s : Side} {u : Wall} {p : CodedCursor}
    (hk : ordinary k) (hw : PassWordOK k s p.2.1)
    (h : Realized k s u p) (hn : ¬p.2.1.ready) (he : (p.2.1.sites s ∩ s.ray).Nonempty) :
    Realized k s u (afterWalk k s p) := by
  haveI : IsProbabilityMeasure (p.2.1.field k) := isProbabilityMeasure_word_field hk.1 p.2.1
  have hlaw := hasLawOn_translate_word hk.1 p.2.1 (N7_3Geometry.connectX s p.2.1)
  have hword : (afterWalk k s p).2.1 = p.2.1.atNewRoot k (N7_3Geometry.connectX s p.2.1) := by
    unfold afterWalk
    rw [if_neg he.ne_empty]
    exact N42_1UpdateExact.root_eq hw.1 k _
  refine ⟨by unfold afterWalk; rw [if_neg he.ne_empty], ?_⟩
  have h1 : ∀ᵐ f ∂p.2.1.field k, Reached k s u (afterWalk k s p)
      (pullAdd hWin (fun z => z + (N7_3Geometry.connectX s p.2.1 : ℂ)) (fun _ => 0) f) := by
    filter_upwards [h.2] with f hf
    exact AdvanceWalk hk hf hn he
  have h2 := N7_3OnePass.ae_map_of_ae hlaw.1 (p := fun y => Reached k s u (afterWalk k s p) y) h1
  rw [hlaw.2] at h2
  rw [hword]
  exact h2

end IGBlueprint.Lib.N8_1StageAlign
