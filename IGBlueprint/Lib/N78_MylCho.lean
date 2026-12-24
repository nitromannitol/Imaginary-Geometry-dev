import IGBlueprint.Lib.N78_MyqTop
import IGBlueprint.Lib.N78_MysTop
import IGBlueprint.Lib.N78_Mxw

/-!
# Node 78.1, root of `cross_exists`: `ChordStepB` from `VanishStep` and `SameStep`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

/-- `ChordStepB` from its two open parts; `HeadStep` and `RepStep` are proved. -/
theorem chordStepB_of_two (hvan : N78_Mxw.VanishStep) (hsm : N78_Mxw.SameStep) : N78_Mxw.ChordStepB :=
  N78_Mxw.chordStepB_of N78_Myq.headStep hvan N78_Mys.repStep hsm

end IGBlueprint.E3
