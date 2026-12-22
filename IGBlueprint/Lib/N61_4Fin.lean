import IGBlueprint.Lib.Stm61_4
import IGBlueprint.Lib.N61_4FinTop
import IGBlueprint.Lib.N47_2FinPie

/-!
# Node 61.4, harmonic nullity of internal pinches on both sides

`n61_4` is the frozen statement, without hypotheses. Neither 47.2 nor 52.1 is used as a statement; from the proof of 47.2 only
`pieceFresh` is used: the inner pieces of an arm are pieces of rays which have not met them before.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N61_4Fin

/-- **61.4.** -/
theorem n61_4 : IGBlueprint.Lib.Stm.n61_4 := n61_4_of_fresh N47_2Fin.pieceFresh

end IGBlueprint.Lib.N61_4Fin
