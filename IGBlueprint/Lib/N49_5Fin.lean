import IGBlueprint.Lib.N49_5FinAsm
import IGBlueprint.Lib.N49_5FinPth
import IGBlueprint.Lib.N49_5FinGeo
import IGBlueprint.Lib.N49_5FinLim
import IGBlueprint.Lib.N49_5FinPrd
import IGBlueprint.Lib.N49_5FinCtF

/-!
# Node 49.5: extension from dense labels to a fixed new target

`n49_5_of`: the statement (`N49_5FinDefs.lean`), from 35.3 alone.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib

/-- **49.5**, from 35.3. -/
theorem n49_5_of (h35 : Open35_3) : Statement :=
  statement_of pathStep cutStep geoStep uniqStep limStep prodStep h35

end IGBlueprint.Lib.N49_5Fin
