import IGBlueprint.Lib.PrintedP4Shared

/-!
The conclusion of the no side change and no retracing statements of Theorem 1.9 of Imaginary Geometry IV,
for a pair of lines.
-/

set_option autoImplicit false

noncomputable section

open Set

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-- Neither line leaves the other once it runs on it, and neither runs back along itself. -/
def CleanPair (a b : Passage) : Prop :=
  NoLeaving univ a b ∧ NoLeaving univ b a ∧ NoRetrace a ∧ NoRetrace b

end IGBlueprint.PrintedIV
