import DL78.E4Good2
import IGBlueprint.Lib.N78_RcvDec
import J78.E4Obs
import IGBlueprint.Lib.N78_1FinWrdB

/-! C1 of the root of `decor_cross` (node 78.1): the marks of the two observed lines, read in the disk chart. By w1.
NOT to be used before igx-s1 has read it.

`trueDec p e m` is a function of the experiment and of the two observed lines `m` alone.

* `F` = the disk chart of the region (`diskChart`, unit disk to the component of 0 off the two lines).
* `G = log ∘ F ∘ exp` on the closed left half plane (off the pole), `G ζ - ζ → log F'(0)` at `-∞`. The angle `y` of the
  disk is the point `i y`; going up, the region is on the left.
* Receiver of `j`: the angles where the boundary runs along the arc `e.arc j` of line `j`, from the side from which path
  `j` arrives. The seed of `j` lies above path `j` (in logarithmic coordinates) iff `e.side j ≠ j`, so on `Base` (where
  `e.side false ≠ e.side true`) iff `e.side false`, for both `j`. Seed above: the path arrives from the right of the line,
  the boundary runs against the line (`RunsDown`). Seed below: from the left, `RunsUp`.
* Offsets: 0 for the first line; for the second, the turn which puts its receiver between the first one and its next copy.
* Lift of line `j`: the continuous logarithm which passes through `G` at the middle of its receiver, moved by the offset.
* Height at `y`: if near `y` the boundary `G` runs along the `k`-th turn of the lift of line `j`, forward in time,
  `πχ/2 - λ - (j ? d : 0) - k r`; backward, `λ - 3πχ/2 - (j ? d : 0) - k r`. Self-contacts and contacts of the two
  lines change nothing unless `j`, `k` or the direction changes, so there are finitely many jumps.

Why these numbers: a flow line has `-λ' + χ·winding` on its left and `λ' + χ·winding` on its right, `λ' = λ - πχ/2`, and
the coordinate change subtracts `χ arg F'`. Along a side the winding of the line and of the boundary differ by 0 (same
direction) or `-π` (opposite), whatever the line does elsewhere. The same numbers in the half plane chart are
`coneHeights` of `LensFields` (node 29.7). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

namespace Datum

























end Datum

variable (p : PairParameters) (P : Measure DirectedPair)



/-- Piece: a measurable marking with the true marks. -/
theorem decor_exists (hp : p.good) (hP : OrderedResampling p P) :
    ∃ δ : Decor, (∀ e, Measurable (δ e)) ∧ Measurable δ.field ∧ TrueData p P δ :=
  IGBlueprint.Lib.N78_Rcv.decor_exists p P hp hP

/-- Piece: the true marks are a good observation, matched, and the paths arrive at the receivers. -/
theorem goodOn_of_trueData (hp : p.good) (hP : OrderedResampling p P) (δ : Decor) (h : TrueData p P δ) :
    GoodOn p P δ :=
  goodOn_of_pieces p P hp hP δ h


end IGBlueprint.E3
