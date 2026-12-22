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
import IGBlueprint.Lib.N8_1_StartTravel
/-! 8.1/57: the start cursor is realized by an actual pass. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

def Reached (k : ℝ) (s : Side) (u : Wall) (p : CodedCursor) (h : HField) : Prop :=
  ∃ (P : Pass) (n : ℕ), P.k = k ∧ P.side = s ∧ P.data = u ∧
    CursorGeom k s u P.field (P.cursor n) ∧ (P.cursor n).done = false ∧
    (P.cursor n).w = p.2.1 ∧ (P.cursor n).h = h ∧ (P.cursor n).past = p.2.2.2 ∧
    ∀ z : N42_1ChartRead.K, p.1 z = (P.cursor n).chart z

def Realized (k : ℝ) (s : Side) (u : Wall) (p : CodedCursor) : Prop :=
  p.2.2.1 = false ∧ ∀ᵐ h ∂p.2.1.field k, Reached k s u p h

theorem BeginRealized {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} (hu : u.valid) :
    Realized k s u (start8 (passWord k s u)) := by
  refine ⟨rfl, ae_of_all _ fun h => ?_⟩
  refine ⟨⟨k,s,u,h⟩, 0, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, fun z => rfl⟩
  exact cursorGeom_beginPass hk s hu h

end IGBlueprint.Lib.N8_1StageAlign
