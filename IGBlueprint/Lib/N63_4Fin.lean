import IGBlueprint.Lib.N63_4FinAsm
import IGBlueprint.Lib.N63_4FinCht
import IGBlueprint.Lib.N63_4FinWst
import IGBlueprint.Lib.N63_4FinEst
import IGBlueprint.Lib.N63_4FinNear

/-!
# Node 63.4: neither direct corner suffices at five

`n63_4_of`: **63.4**, from 35.3 alone.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N63_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Open35_3)

/-- **63.4**, from 35.3. -/
theorem n63_4_of (h35 : Open35_3) : Statement :=
  statement_of positiveStep knownStep (nearStep_of h35) westStep eastStep chartStep

end IGBlueprint.Lib.N63_4Fin
