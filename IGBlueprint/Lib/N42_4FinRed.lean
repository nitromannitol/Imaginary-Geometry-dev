import IGBlueprint.Lib.N40_3FinPerAll
import IGBlueprint.Lib.N42_4FinAsm
import IGBlueprint.Lib.N42_4FinBak
import IGBlueprint.Lib.N42_4FinChd

/-!
# Node 42.4: the two steps which are left

`n42_4_of_two`: node 42.4 from `InStep` and `OutStep`. Node 40.3 (`N40_3Fin.n40_3_rep`), the law of the fields of all gaps (`lawStep`) and
the facts about the chord (`chordStep`) are proved.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N42_4Fin

/-- **Node 42.4 from the two steps about the lines in a gap.** -/
theorem n42_4_of_two (hI : InStep) (hO : OutStep) : Stm42_4 :=
  n42_4_of_steps N40_3Fin.n40_3_rep hI hO lawStep chordStep

end IGBlueprint.Lib.N42_4Fin
