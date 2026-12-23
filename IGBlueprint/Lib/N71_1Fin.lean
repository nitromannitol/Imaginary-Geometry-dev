import IGBlueprint.Lib.N71_1FinCls
import IGBlueprint.Lib.N49_2FinNst

/-!
# Node 71.1: proper and plane duality, filling and reversal

`n71_1_nodes`: the statement of the shared main (`Statement R`, `N71_1FinDefs`) from the nodes it combines: 66.3, 70.2, 47.4, 53.5, 68.3, 68.4 (corrected text), 44.2.
`n71_1_of`: the same with 70.2 derived from 66.3 and 42.2, over the corrected rooted filling `N49_2Fin.rootFillN`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N71_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_2Fin (rootFillN)

/-- **71.1** from the nodes it combines, for each choice `R` of the rooted fillings. -/
theorem n71_1_nodes {R : Rooting} (h47 : N47_4Fin.Statement) (h53 : N53_5Fin.Shared53_5) (h66 : N50_1Fin.Open66_3) (h70 : Low70_2)
    (h68 : N68_3Fin.Statement R) (h684 : N68_4Fin.Statement) (h44 : N44_2Fin.Statement) : Statement R :=
  statement_of h66 h70 h47 h53 (phys_of h68 h44) (back_of h68 h44) (cross_of h68 h684 h44) (low68_3_of h68) (high44_2_of h44)

/-- 70.2 from 66.3 and 42.2. -/
theorem low70_2_of (h66 : N50_1Fin.Open66_3) (h42 : N47_2Fin.Open42_2) : Low70_2 := N69_4Use.low_range h66 h42

/-- **Node 71.1**, from its inputs 42.2, 44.2, 47.4, 53.5, 66.3, 68.3 and 68.4. -/
theorem n71_1_of (h42 : N47_2Fin.Open42_2) (h44 : N44_2Fin.Statement) (h47 : N47_4Fin.Statement) (h53 : N53_5Fin.Shared53_5) (h66 : N50_1Fin.Open66_3)
    (h68 : N68_3Fin.Statement rootFillN) (h684 : N68_4Fin.Statement) : Statement rootFillN :=
  n71_1_nodes h47 h53 h66 (low70_2_of h66 h42) h68 h684 h44

end IGBlueprint.Lib.N71_1Fin
