import IGBlueprint.Lib.N42_4FinRed
import IGBlueprint.Lib.N42_4FinIns
import IGBlueprint.Lib.N42_4FinOut

/-!
# Node 42.4: strict words through all occupied disks

`n42_4_of`: the shared statement of node 42.4 from the shared statements of nodes 40.4 and 42.2. Node 40.3 and node 42.3 are used with
their proofs. The lines run on the chords (`inStep`, from 40.4 and 42.2) and exhaust them (`outStep`, from 40.4 and 42.3).
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N42_4Fin

/-- **42.4. Strict words through all occupied disks.** -/
theorem n42_4_of (h404 : N40_4Fin.Stm40_4) (h42 : N47_2Fin.Open42_2) : Stm42_4 :=
  n42_4_of_two (inStep h404 h42) (outStep h404)

end IGBlueprint.Lib.N42_4Fin
