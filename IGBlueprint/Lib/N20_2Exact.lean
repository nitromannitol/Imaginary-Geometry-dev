import IGBlueprint.Lib.N2_4GapStage
import IGBlueprint.Lib.N20_2LandingInput

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N20_2

/-- The separated one-mark chordal trace lands at the marked point at or below
the exact-landing threshold. -/
theorem rightLanding {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hc : ρ ≤ crit q) :
    RightLanding q ρ :=
  rightLanding_of_rat_exposed hq hc fun _ hx _ _ hR =>
    N2_4.ae_rat_exposed_at_contact hq hρ hc hx hR

end IGBlueprint.Lib.N20_2
