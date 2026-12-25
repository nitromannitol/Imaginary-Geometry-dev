import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N29_7FinRun
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.S76WeldingData
import Mathlib

/-!
# Section 8, pieces, part d: the list of the pieces of the slit plane (8.S1)

The existence of a list and the measurability of `coneCut` are the statements of piece 8.S1 (`S08S1.slit_pieces`, `slit_pieces_oriented`).
Here is what they do not say: the list misses no component.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk08

/-- The two laws of a curve from `0` to `∞` which cut a cone of weight `w`: the outward whole-plane curve (`coneSlit`, 16.2), and the
inward one, read backwards from `0` to `∞` (9.1). -/
def slitLaw (γ w : ℝ) (inwards : Bool) : Measure Curve :=
  if inwards then zipperOrientedLaw γ w else wpTrace (γ ^ 2) (w - 2) 0

end MoT.Sk08
