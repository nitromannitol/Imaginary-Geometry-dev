import IGBlueprint.Lib.N58_1FinAsm
import IGBlueprint.Lib.N58_1FinClr
import IGBlueprint.Lib.N58_1FinLst

/-!
# Node 58.1: a single boundary branch witnessing fusion

`n58_1_of`: 58.1 (`Statement`, Lib/N58_1FinDefs.lean), from 35.3 alone.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N58_1Fin

/-- **58.1**, from 35.3. -/
theorem n58_1_of (h35 : Open35_3) : Statement :=
  statement_of missStep clearStep skipStep readStep listStep faceStep N51_1Fin.treeStep h35

end IGBlueprint.Lib.N58_1Fin
