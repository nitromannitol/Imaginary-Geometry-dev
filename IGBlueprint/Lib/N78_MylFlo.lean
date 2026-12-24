import IGBlueprint.Lib.N78_MufRoo
import IGBlueprint.Lib.N78_MufLaw
import IGBlueprint.Lib.N78_MwaTop
import IGBlueprint.Lib.N78_MwbTop
import IGBlueprint.Lib.N78_MwcTop
import IGBlueprint.Lib.N78_MweKep
import IGBlueprint.Lib.N78_MweHit
import IGBlueprint.Lib.N78_MxtTop
import IGBlueprint.Lib.N78_MufTlm
import IGBlueprint.Lib.N78_MxhFin
import IGBlueprint.Lib.N78_MynFin
import IGBlueprint.Lib.N78_MyoTop
import IGBlueprint.Lib.N78_MymFin

/-!
# Node 78.1, root of `cross_exists`: `cx_flow` from `TwinStep`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

/-- The text of `cx_flow` from `TwinStep` (proved in `N78_MwdTop`, put in in `N78_MylEnd`). -/
theorem cxFlow_of (htwin : N78_Muf.TwinStep) : N78_Muf.CxFlow :=
  N78_Muf.cxFlow_of_steps N78_Mwa.glueStep N78_Mwb.chordStep N78_Mwc.coverStep htwin
    (N78_Muf.lawStep_of N78_Mwe.keptMeas N78_Muf.lensStep (N78_Mxh.chamberStep_of N78_Mym.fitStep N78_Myn.markStep N78_Myo.pieceStep) N78_Mxt.tipStep) N78_Mwe.keptMeas N78_Mwe.hitMeas

end IGBlueprint.E3
