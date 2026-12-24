import IGBlueprint.Lib.N11_4TrimRegionStep
import IGBlueprint.Lib.N11_4TrimWordStep
import IGBlueprint.Lib.N11_4SetupPremises

/-! # Node 11.4: the word step and the region step of the alternative chord for `.redraw`

Both are stated in the words of `TrimAltWordStep` and `TrimAltRegionStep`.  The one hypothesis is `TrimAltSidesStep`, the description of each
side of the alternative chord.  What it asks of the gates and of the completion is read off `TrimAltSetup`. -/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib

/-- **The word step** for `.redraw`, from the sides. -/
theorem ourWord (hsides : TrimAltSidesStep .redraw) : TrimAltWordStep .redraw := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hroom
  obtain ⟨N, B, hB, h⟩ := trimAltWordStep_of_sides hsides J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hroom
  exact ⟨N, B, hB, fun phys W x₀ R Φ setup x ok hs =>
    h phys W x₀ R Φ setup x ok hs (setup.gateNear ok hs) (setup.completionArc ok hs) (setup.gateFoot ok hs)⟩

/-- **The region step** for `.redraw`, from the sides. -/
theorem ourRegion (hsides : TrimAltSidesStep .redraw) : TrimAltRegionStep .redraw := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hroom N B phys W x₀ R Φ setup x ok hs hword
  exact trimAltRegionStep_of_sides hsides J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hroom N B phys W x₀ R Φ setup x ok hs
    (setup.gateNear ok hs) (setup.completionArc ok hs) (setup.gateFoot ok hs) hword

end IGBlueprint.Lib.N11_4
