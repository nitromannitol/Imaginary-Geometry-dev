import IGBlueprint.Lib.Stm34_5
import IGBlueprint.Lib.N34_5Fin
import IGBlueprint.Lib.N34_5FinGro

/-!
# Node 34.5 from 34.2, 34.3 and 34.4
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N34_5Fin

/-- **Node 34.5** from 34.2, 34.3 and 34.4. -/
theorem n34_5_top (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) : IGBlueprint.Lib.Stm.n34_5 :=
  n34_5_of h2 h3 h4 growStep

end IGBlueprint.Lib.N34_5Fin
