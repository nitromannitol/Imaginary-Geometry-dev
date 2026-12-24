import IGBlueprint.Lib.Stm34_4
import IGBlueprint.Lib.Stm53_4
import IGBlueprint.Lib.N53_3Fin
import IGBlueprint.Lib.N53_4Fin

/-!
# Node 53.4 from 53.1 and 53.3

`n53_4_end`: node 53.4 in the wording of the shared repository, with 53.1 and 53.3 replaced by their inputs. `n53_4_frozen`: the frozen text.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (Open34_2 Open34_3 Open34_4)

/-- **Node 53.4** from 34.2, 34.4, 36.2 (repaired) and the splitting lemma of 33.2. -/
theorem n53_4_end (hs : N46_2Fin.Split) (h2 : Open34_2) (h34 : IGBlueprint.Lib.Stm.n34_4) (h36 : N36_2Fin.Repaired36_2) : N53_4Fin.Shared53_4 :=
  N53_4Fin.n53_4_of h2 (N53_1Fin.n53_1_corrected_of hs h34 h36) (n53_3_end hs h34 h36)

/-- The same in the frozen wording, with 36.2 from 34.2, 34.3, 34.4 and 35.3. -/
theorem n53_4_frozen (hs : N46_2Fin.Split) (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : N36_2Fin.Open35_3) : IGBlueprint.Lib.Stm.n53_4 :=
  N53_4Fin.frozen (n53_4_end hs h2 h4 (N36_2Fin.n36_2_end h2 h3 h4 h35))

end IGBlueprint.Lib.N53_3Fin
