import IGBlueprint.Lib.N76_5TailPremises
import IGBlueprint.Lib.LocRem

/-! The seam of the cone is locally removable, given its shadow charts. -/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N76_5Tail

theorem SeamShadow.locRem {E : Set ℂ} (h : SeamShadow E) : IGBlueprint.LocRem E := by
  obtain ⟨K, hK, hE⟩ := h
  exact IGBlueprint.LocRem.of_countable_charts 0 hK hE

end IGBlueprint.Lib.N76_5Tail
