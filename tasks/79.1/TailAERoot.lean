import TailRestDef

/-!
# 79.1: line 2 has a stopped tail in every cut (L4)
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport MeasureTheory Set

theorem tailAE_of (p : PairParameters) (R : TailRest p) : TailAE BorelReader p := by
  intro X Rd _ hAg I good x₁ _
  filter_upwards [R I good] with h hh
  intro hl J₁ Φ₁ hc
  obtain ⟨-, mem, ho, -, A, T, Φ, hA, hG, hΦ, hΦc⟩ := hc
  have gJ := (hAg J₁ mem).1
  exact hh hl J₁ gJ.1 gJ.2.1 ho A T Φ Φ₁ hA hG hΦ hΦc

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.tailAE_of
