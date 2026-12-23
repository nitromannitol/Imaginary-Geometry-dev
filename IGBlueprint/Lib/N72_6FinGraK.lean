import IGBlueprint.Lib.N72_6FinGraJ
import IGBlueprint.Lib.N72_8FinKnw

/-!
# Node 72.6, `GraphStep` from five parts

`knownStep_of_inputs`: the second clause of 72.8 is proved from the ground inputs. `graphStep_of_five`: `GraphStep` from the ground inputs and `RoughStep`, `PastStep`,
`BankStep`, `JoinStep`, `MeanStep`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_6Fin.Gra
open IGBlueprint IGBlueprint.Lib

theorem knownStep_of_inputs (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4)
    (h25 : N43_2Fin.R25.Repaired25_6) (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1) : KnownStep :=
  fun _ hp => N72_8Fin.known_of_inputs hs h2 h3 h4 h25 h35 h42 h46 hp.1 hp.2.1

/-- **`GraphStep` from five parts** and the inputs of the first half. -/
theorem graphStep_of_five (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4)
    (h25 : N43_2Fin.R25.Repaired25_6) (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
    (hR : RoughStep) (hP : PastStep) (hB : BankStep) (hJ : JoinStep) (hM : MeanStep) : GraphStep :=
  graphStep_of hs h2 h3 h4 h25 h35 h42 h46 (knownStep_of_inputs hs h2 h3 h4 h25 h35 h42 h46) hR hP hB hJ hM

end IGBlueprint.Lib.N72_6Fin.Gra
