import IGBlueprint.Lib.N72_7FinAbtAsn
import IGBlueprint.Lib.N72_7FinAbtNul
import IGBlueprint.Lib.N72_7FinAbnAsm

/-!
# Node 72.7, `AbvTurnN`

`abvTurnN`: **`AbvTurnN`**. `aboveStep_of_side`, `aboveStep_of_bank`: what is left of `AboveStep`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_7Fin

/-- **The turn of the left bank, for late cuts.** -/
theorem abvTurnN : AbvTurnN := Abt.abvTurnN_of Abt.abtNul

/-- `AboveStep` needs only the side of the walk. -/
theorem aboveStep_of_side (h : AbvSideN) : AboveStep := aboveStep_of_late h abvTurnN

/-- `AboveStep` from the three parts of the side. -/
theorem aboveStep_of_bank (h1 : AbsCut) (h2 : AbsNear) (h3 : AbsBankN) : AboveStep := aboveStep_of_side (abvSideN_of h1 h2 h3)

end IGBlueprint.Lib.N72_7Fin
