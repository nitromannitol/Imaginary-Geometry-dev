import IGBlueprint.Lib.N72_7FinAbtFin
import IGBlueprint.Lib.N72_7FinAcvCut
import IGBlueprint.Lib.N72_7FinAcnNear
import IGBlueprint.Lib.N72_7FinAbkJoi
import IGBlueprint.Lib.N72_7FinAbuRep
import IGBlueprint.Lib.N72_7FinAsi
import IGBlueprint.Lib.N72_7FinAbd
import IGBlueprint.Lib.N72_7FinAbbAsm
import IGBlueprint.Lib.N72_7FinAboFin
import IGBlueprint.Lib.N72_7FinAbuNul

/-!
# Node 72.7: `AbsBankN` and `AboveStep`, proved
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_7Fin

theorem absBankN : AbsBankN := absBankN_of_two abkOld (abkNew_of_rep Abu.abkNulR abkSid abkDom abkBnk)

theorem abvSideN : AbvSideN := abvSideN_of absCut absNear absBankN

/-- **The passage at the start of the lap above the critical weight.** -/
theorem aboveStep : AboveStep := aboveStep_of_bank absCut absNear absBankN

end IGBlueprint.Lib.N72_7Fin
