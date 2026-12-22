import IGBlueprint.Lib.Stm30_1
import IGBlueprint.Lib.N30_1FinClose
import IGBlueprint.Lib.N30_1FinKoebeSetup
import IGBlueprint.Lib.N30_1FinKoebeDecay
import IGBlueprint.Lib.N30_1FinKoebeReflect
import IGBlueprint.Lib.N30_1FinKoebeLength
import IGBlueprint.Lib.N30_1FinKoebeLimit
import IGBlueprint.Lib.N30_1FinKoebeBoundaryFull
import IGBlueprint.Lib.N30_1FinKoebeCharts
import IGBlueprint.Lib.N30_1FinKoebeFaces

/-!
# Koebe's circle domain theorem for finitely connected domains, and node 30.1

`koebe` has no hypotheses. `n30_1_of_n28_2` is the frozen statement of node 30.1 from node 28.2.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N30_1Proof

open IGBlueprint IGBlueprint.Lib.N30_1FinKoebe IGBlueprint.Lib.N30_1Fin

/-- **Koebe's circle domain theorem** for finitely many holes. -/
theorem koebe : GoalKoebe := koebe_of goalSetup_holds (goalDecay goalReflect goalLength) goalLimit

/-- Every face of a window cut by finitely many simple arcs is uniformized by a circular domain. -/
theorem faces : GoalFaces := goalFaces koebe goalBoundary_full goalCharts

/-- **Node 30.1**, from node 28.2. -/
theorem n30_1_of_n28_2 (h28 : type_of% @IGBlueprint.n28_2) : IGBlueprint.Lib.Stm.n30_1 := n30_1_of_faces faces h28

end IGBlueprint.Lib.N30_1Proof
