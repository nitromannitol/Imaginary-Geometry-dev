import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N9_1FinFour

/-! # Node 7.1, with the level-line reversal at four proved -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N7_1Final

open IGBlueprint

theorem n7_1 :
    (∀ a b : ℝ, -2 < a → -2 < b → AdjacentReversal 4 a b) ∧
    (∀ w : Word, w.legal → w.atMostOne →
      ReversalByPowers 4 w ∧ reverseLaw (chordal 4 w) = chordal 4 w.check) ∧
    ∀ b, reversalExponent 4 b = 0 :=
  N7_1.n7_1_of fun w hw _ => N9_1Fin.reversal_four w hw

end IGBlueprint.Lib.N7_1Final
