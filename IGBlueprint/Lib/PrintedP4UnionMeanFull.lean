import IGBlueprint.Lib.PrintedP4UMFAny
import IGBlueprint.Lib.PrintedP4WholeEnds

/-! The mean field off the traces is a function of the record, for several lines with stops on whole
lines. -/

set_option autoImplicit false

namespace IGBlueprint.PrintedIV

/-- **The mean as a function of the record**, without hypotheses. -/
theorem union_mean_full : UnionMeanFull :=
  union_mean_full_of oneSidedEndsFull

end IGBlueprint.PrintedIV
