import J78.E4Obs
import Mathlib.Probability.Kernel.Representation
import IGBlueprint.Lib.N78_1FinWrdB

/-! Root of `Domination` (lem:annobserver, IG.tex 35486) with the coupling clause, in two open pieces. By w1.

`DominationC` is `Domination` of board2/w15/DL/Root.lean word for word with `FlowClause` added. The two pieces:

* `moving_law`: "Given these data and one of the full paths the following rule gives the conditional law of the other"
  (second assertion). A member: `ρ` = the law of (cut data, held path, held crossing) in the local observation, `κ` = the
  moving crossing drawn chamber by chamber from the fields of `(I.word p _ A D)`, a success = the tests. Also the two
  bookkeeping facts it needs: the trial apart from its field is a measurable function of paths and rays, and the crossing
  is one of the cut and the full paths.
* `chamber_glue`: the Gaussian Markov property of the flow lines in the chambers. A member: `lam` = the field of the cut
  region given both crossings (independent GFFs in the complementary components, flow line boundary values), `N` = the GFF of
  the region cut by the held path only (`N j`: held path `j`). Drawing the moving crossing and then `lam` gives `N`.

From these, `domination_of_pieces`: the field sampler of the decoration is a sampler of `lam`, and the success law of
(held datum, field) is below the law with the Gaussian conditional law. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)







/-! ### The two pieces -/







/-! ### Measurability -/














/-! ### The clause from the moving law -/



/-! ### `DominationC` -/



end IGBlueprint.E3
