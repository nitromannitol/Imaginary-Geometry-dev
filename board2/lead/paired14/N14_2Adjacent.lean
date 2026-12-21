import IGBlueprint.Lib.N14_2Family
import IGBlueprint.Lib.N14_2Rules
import IGBlueprint.Lib.N14_2Pair
import IGBlueprint.S07

/-! The two cited adjacent-reversal inputs are confined to this step. -/
set_option autoImplicit false
namespace IGBlueprint.Lib.N14_2
open IGBlueprint

theorem ordinary_adjacent {k : ℝ} (hk : ordinary k) (l r : ℝ) (hl : -2 < l) (hr : -2 < r) :
    AdjacentReversal k l r := by
  rcases hk.2.lt_or_eq with h|rfl
  · exact n3_2 k l r ⟨hk.1,h⟩ hl hr
  · exact n7_1.1 l r hl hr

end IGBlueprint.Lib.N14_2
