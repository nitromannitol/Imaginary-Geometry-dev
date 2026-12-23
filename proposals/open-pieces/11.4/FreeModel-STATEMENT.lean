import IGBlueprint.Lib.N11_4FreeModel

/-!
# Node 11.4: the model of the walk-free departure

The fixed geometry which is left of the walk-free departure: no chord with flanks occurs in it.
`departureDesign_free` turns it into the body of `DepartureDesign` for `Shape.free`.
-/

noncomputable section

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R

theorem freeModel (J : Junction) (hJ : J.OK) (hU : ∃ c, Uses (J.box .free).X J.e c)
    (r : Side → ℝ) (hr : ∀ s, -2 < r s) : FreeModel J r := by
  sorry

end Lib.N11_4F
end IGBlueprint
