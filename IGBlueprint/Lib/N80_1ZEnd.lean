import IGBlueprint.Lib.N80_1ZTop
import IGBlueprint.Lib.N80_2FinDefs
import IGBlueprint.Lib.N79_1DkfSec
import IGBlueprint.Lib.N79_1DkmTop

/-!
# Node 80.1

`IGBlueprint.QSep80.n80_1_lines` of the other group with its three hypotheses proved: `Grow` by `N79_1Dkm.growsExist`, the nesting of the lines by
`N79_1Dkf.linesNested`, `LinesFollow` by `N79_1Dkf.refFollows`. Nothing is left open; the node 79.1 itself is not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_1Z

open IGBlueprint

/-- Every marked separated cut grows to every level. -/
theorem grow (p : PairParameters) (hp : p.good) (M : OuterObservation) : QRoot80.Grow p M :=
  fun _ hI hs _ _ hsm => N79_1Dkm.growsExist hp hI hs hsm

/-- The line built from the radial run is the line of the field. -/
theorem linesFollow (p : PairParameters) (hp : p.good) (M : OuterObservation) : QSep80.LinesFollow p M :=
  fun I hI hs _ x hx ht L hL => N79_1Dkf.refFollows p I hp hI hs ht x hx L hL

/-- **Node 80.1**, without hypotheses (`Root802.T80_1` is its frozen text). -/
theorem node80_1 : Root802.T80_1 := fun p hp M hM hm =>
  QSep80.n80_1_lines p hp M hM hm (grow p hp M) (fun I hI hs _ => N79_1Dkf.linesNested p I hp hI hs false) (linesFollow p hp M)

end IGBlueprint.Lib.N80_1Z
