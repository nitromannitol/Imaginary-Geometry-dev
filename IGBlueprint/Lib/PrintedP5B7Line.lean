import IGBlueprint.Lib.PrintedP5B7Defs
import IGBlueprint.Lib.PrintedP5HeightDefs
import IGBlueprint.Lib.PrintedP5B7c

/-!
# IG IV, Theorem 1.7, part B, one line alone: the record

`lineRecord`: one whole line and its height. The law of every test given this record is `nor_line` in
`PrintedP5NorLine`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- One whole line and its height at the reference size for `1`; in the whole plane the height is not seen. -/
def lineRecord (b : Background) (F : Fld b.U → OffRay) (N : ℝ → Fld b.U → ℤ) (f : Fld b.U) :
    (ℚ → Option Curve) × ℤ :=
  ((F f).sample, if b.U = ⊤ then 0 else N (refSize (F f) 1) f)

end IGBlueprint.PrintedP5
