import IGBlueprint.Lib.N3_2Left

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace IGBlueprint.Lib.N3_2
open IGBlueprint

/-- All the remaining assembly of adjacent-weight reversal follows from the
actual holder rectangles and the positive one-force carrier. -/
theorem reversal_of_rectangle_and_one_force {k a b : ℝ} (hk : flowing k) (ha : -2<a) (hb : -2<b)
    (rect : ∀ u v : ℝ, -2<u → -2<v → AdjacentRectangle k u v)
    (hOne : PositiveOneForceStar k) :
    inChart antiExchange ((adjLaw k a b).map Curve.rev)=adjLaw k a b :=
  invariance_of_left_pastes_of hk ha hb rect hOne (fun _ _ hu hv=>left_pastes hk hu hv)

end IGBlueprint.Lib.N3_2
