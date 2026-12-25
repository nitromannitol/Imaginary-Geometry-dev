import IGBlueprint.Lib.PrintedP4FullAssembly
import IGBlueprint.Lib.PrintedP4UMFAny
import IGBlueprint.Lib.PrintedP4WholeEnds

/-!
# IG IV, Theorem 1.8 in the upper half plane, full form

The assembly with its two hypotheses proved: the mean is known to the record, by the one-sided ends
along interior lines, and the free tip.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.PrintedIV

theorem commutationHalfPlaneFullNarrow_holds : CommutationHalfPlaneFullNarrow :=
  commutationHalfPlaneFullNarrow_of_mean (union_mean_full_of oneSidedEndsFull)

end IGBlueprint.PrintedIV
