import IGBlueprint.Lib.N7_1All

/-!
# Node 7.1: the reversal clause

`core_reversal_four` is the clause of node 7.1 in the form used by `N7_1.n7_1_of`; it is
`N7_1All.reversal_four`, which holds for every legal word.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N7_1R

open IGBlueprint IGBlueprint.Lib

theorem core_reversal_four :
    ∀ w : Word, w.legal → w.atMostOne → reverseLaw (chordal 4 w) = chordal 4 w.check :=
  fun w hw _ => N7_1All.reversal_four w hw

end IGBlueprint.Lib.N7_1R
