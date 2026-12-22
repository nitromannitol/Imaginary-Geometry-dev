import IGBlueprint.Lib.N29_8PlaneUniq

/-!
# Node 29.8, from the plane to the fibres: every scaled lens has a code (statement)

`HasCode`: a scaled lens of a clean first ray has a code in the relation with its indices. The path and the pulled
fields of the code are then those of the lens by `rel_unique` (`N29_8PlaneFix.lean`).
-/

set_option autoImplicit false
noncomputable section
open Set

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_7Fin

/-- **Every scaled lens has a code** (statement, proved in `N29_8PlaneHas.lean`). -/
def HasCode : Prop := ∀ (p : Seed) (θ φ : ℝ) (a b : RayPath) (l : Lens) (n j : ℕ) (k : ℤ), Clean (rayDecode a) →
  N29_8Geo.Pair p θ φ (rayDecode a) (rayDecode b) →
    l.incident (sheets p θ (rayDecode a).sequence 0) (sheets p θ (rayDecode a).sequence 1) → l.scaled →
      Key l n j k → ∃ c : Cd, Rel n j k a b (toCode c)

end IGBlueprint.Lib.N29_8Plane
