import IGBlueprint.Lib.N36_2Fin
import IGBlueprint.Lib.N36_2FinFub
import IGBlueprint.Lib.N36_2FinScl
import IGBlueprint.Lib.N34_5FinTop

/-!
# Node 36.2 from 34.2, 34.3, 34.4 and 35.3

All steps are proved; 34.5 is taken from its proof from 34.2, 34.3 and 34.4.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint.Lib.N34_5Fin (Open34_2 Open34_3 Open34_4 n34_5_top)

/-- **Node 36.2** from the exact statements of 34.2, 34.3, 34.4 and 35.3. -/
theorem n36_2_end (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : Open35_3) : Repaired36_2 :=
  n36_2_of fubStep scaleStep h3 h4 (n34_5_top h2 h3 h4) h35

end IGBlueprint.Lib.N36_2Fin
