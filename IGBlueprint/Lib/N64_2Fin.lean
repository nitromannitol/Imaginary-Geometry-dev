import IGBlueprint.Lib.N64_2FinAsm
import IGBlueprint.Lib.N64_2FinFac
import IGBlueprint.Lib.N64_2FinBan
import IGBlueprint.Lib.N64_2FinMis
import IGBlueprint.Lib.N64_2FinSlL
import IGBlueprint.Lib.N64_2FinMsD
import IGBlueprint.Lib.N64_2FinPst
import IGBlueprint.Lib.N64_2FinTai
import IGBlueprint.Lib.N64_2FinWit
import IGBlueprint.Lib.N64_2FinRef

/-!
# Node 64.2: reduction to one boundary-filling cell

The statement as typed is false (`not_statement`, `not_frozen` in `Lib/N64_2FinRef.lean`). `n64_2_of`: the corrected form `Fixed`, in which the
first clause is asked only when the word in the frame of the target is not filling. The only hypothesis is 35.3, in the wording of the shared main.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N64_2Fin

/-- **64.2, corrected**, from 35.3. -/
theorem n64_2_of (h35 : IGBlueprint.Lib.N36_2Fin.Open35_3) : Fixed :=
  statement_of factStep bandStep missStep cellStep measStep frameStep cutStep sideStep tailStep cellEqStep witStep h35

end IGBlueprint.Lib.N64_2Fin
