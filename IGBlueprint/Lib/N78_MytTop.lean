import IGBlueprint.Lib.N78_MygTop
import IGBlueprint.Lib.N78_MykTop
import IGBlueprint.Lib.N78_MyfTop
import IGBlueprint.Lib.N78_MueRec

/-!
# Node 78.1, `pair_agree_boundary`: the shared parts and three tables, nothing assumed

`shared`: all shared parts are proved: the record (`N78_Mue.recStep`) and the cover (`N78_Myk.coverStep`) are put into `N78_Myg.shared_of`. `bankStep`, `edgeStep`,
`heldSideStep`: the tables on the bank, on the outer edge and along the held path.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Myt

open IGBlueprint.Lib.N78_Mue

/-- **The shared parts**, nothing assumed. -/
theorem shared : Shared := N78_Myg.shared_of recStep N78_Myk.coverStep

/-- **`BankStep`**: the table on the bank, nothing assumed. -/
theorem bankStep : BankStep := N78_Myg.bankStep recStep N78_Myk.coverStep

/-- **`EdgeStep`**: the table on the outer edge, nothing assumed. -/
theorem edgeStep : EdgeStep := N78_Myg.edgeStep recStep N78_Myk.coverStep

/-- **`HeldSideStep`**: the sides of the held path, nothing assumed. -/
theorem heldSideStep : HeldSideStep := N78_Myf.heldSide shared

end IGBlueprint.Lib.N78_Myt
