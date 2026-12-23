import IGBlueprint.Lib.N78_MokLnd
import IGBlueprint.Lib.N78_1FinWrdB
import IGBlueprint.Lib.N78_2Support

/-! `CutHeld`, used by Cross.lean. By w1. `lands_measurable` (the landing event is measurable up to null sets) is
group L's, in `IGBlueprint.Lib.N78_MokLnd`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters)

/-- What is known of the cut data and the held crossing `w` (held colour `j`): the cut is good, `w.2` is one of a
crossing pair, and there is a chamber which reaches the far edge. -/
def CutHeld (j : Bool) (w : AnnularCut × Curve) : Prop :=
  w.1.marked ∧ w.1.separated ∧ w.1.outer.matched p ∧ (∃ B : DirectedPair, w.1.crossing B ∧ pr B j = w.2) ∧
    ∃ D ∈ w.1.disks w.2 (!j), (closure D.U ∩ w.1.oneEdge).Nonempty


#print axioms lands_measurable

end IGBlueprint.E3
