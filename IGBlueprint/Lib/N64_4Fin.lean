import IGBlueprint.Lib.N64_4FinAsm
import IGBlueprint.Lib.N64_4FinShr
import IGBlueprint.Lib.N64_4FinMea

/-!
# Node 64.4: contact order on the old lap

`n64_4_of`: the statement (`N64_4Fin.Statement`), from 35.3, 57.2 (the banks and components from a common root) and 63.7 (the banks
from the returns), each. The other listed inputs are not used or are proved.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 64.4** from the part of 57.2 which is used. -/
theorem n64_4_of_lift (h35 : Open35_3) (h57 : RootLift) (h63 : N63_7Fin.Goal) : Statement :=
  statement_of curveStep (spotStep h35 h57 h63) (nullStep h35 h57 h63) shoreStep measStep h35 h57 h63

/-- **Node 64.4**,. -/
theorem n64_4_of (h35 : Open35_3) (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) : Statement := n64_4_of_lift h35 (rootLift_of h57) h63

end IGBlueprint.Lib.N64_4Fin
