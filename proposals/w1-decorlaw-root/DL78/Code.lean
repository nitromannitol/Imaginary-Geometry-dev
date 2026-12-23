import J78.E4Obs
import IGBlueprint.Lib.N5_2FinU
import IGBlueprint.Lib.CurveBorel
import DL78.PiecesDom
import IGBlueprint.Lib.N78_1FinEvt

/-! An a.e. statement on a trial which depends on the trial only through a standard Borel code holds under the law of the
trial. The set where it holds need not be measurable. The reader and the code are those of
board2/manw8/EndsBeforePole.lean (93a80a53a423), written there for the words before the level `u`. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! ### A measurable reader -/


/-! ### The cut in a standard Borel space -/









/-! ### From the source to the law, without measurability of the event -/






end IGBlueprint.E3
