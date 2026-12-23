import IGBlueprint.Lib.N72_3FinRooAsm
import IGBlueprint.Lib.N53_3FinEnd
import IGBlueprint.Lib.N46_3FinRdXEnd
import IGBlueprint.Lib.N42_4Fin
import IGBlueprint.Lib.N40_4Fin
import IGBlueprint.Lib.N44_3Fin
import IGBlueprint.Lib.N44_2Fin
import IGBlueprint.Lib.N36_2FinEnd

/-!
# Node 72.3, `RootStep`: the inputs

`StripLaw` consists of the first clause of 46.3 (`8 ≤ K`) and the clause `inwardGraph` of 53.4 (`K < 8`). Both nodes are finished from nodes of the other group and from
46.1. `lowLaw_of`: the part `K < 8` needs 34.2, 34.3, 34.4, 35.3 and the splitting lemma of 33.2. `highLaw_of`: the part `8 ≤ K` needs also 42.2, 25.6 and 46.1.
`rootStep_of`: `RootStep` from `CfgStep` and these nodes.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin

/-- The law of the path in the strip from the two nodes. -/
theorem stripLaw_of (h46 : N46_3Fin.Stm46_3) (h53 : N53_4Fin.Shared53_4) : StripLaw :=
  ⟨fun K p hK hp => (h46 K p hK hp).1, fun K p hK hp => (h53 K p hK hp).2.1⟩

/-- **The part `K < 8`.** -/
theorem lowLaw_of (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h35 : N36_2Fin.Open35_3) :
    N53_4Fin.Shared53_4 :=
  N53_4Fin.n53_4_of h2 (N53_1Fin.n53_1_corrected_end hs h2 h3 h4 h35).1 (N53_3Fin.n53_3_all hs h2 h3 h4 h35)

/-- **The part `8 ≤ K`.** -/
theorem highLaw_of (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h25 : N43_2Fin.R25.Repaired25_6) (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2)
    (h46 : N46_3Fin.Open46_1) : N46_3Fin.Stm46_3 :=
  N46_3Fin.n46_3_of_nodes h2 (N42_4Fin.n42_4_of N40_4Fin.n40_4_rep h42) (N44_3Fin.n44_3_of h25 (N44_2Fin.n44_2_of h25 h35)) hs h46

/-- **`RootStep` from `CfgStep`** and the open nodes behind the law of the path in the strip. -/
theorem rootStep_of (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) : CfgStep → RootStep :=
  rootStep_of_strip (stripLaw_of (highLaw_of hs h2 h25 h35 h42 h46) (lowLaw_of hs h2 h3 h4 h35))

end IGBlueprint.Lib.N72_3Fin.Roo
