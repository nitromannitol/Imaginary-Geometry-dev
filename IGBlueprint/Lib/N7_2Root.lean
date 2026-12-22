import IGBlueprint.S06
import IGBlueprint.Lib.N7_2

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N7_2Root

theorem reversal_of_four (k : ℝ) (hk : ordinary k)
    (hfour : ∀ w : Word, w.legal → w.atMostOne → ReversalByPowers 4 w)
    (w : Word) (hw : w.legal) (h : w.atMostOne) : ReversalByPowers k w := by
  rcases lt_or_eq_of_le hk.2 with hlt | rfl
  · exact n6_5 k w ⟨hk.1, hlt⟩ hw h
  · exact hfour w hw h

end IGBlueprint.Lib.N7_2Root
