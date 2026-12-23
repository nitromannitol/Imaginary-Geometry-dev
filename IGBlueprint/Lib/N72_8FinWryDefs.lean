import IGBlueprint.Lib.N72_8FinRayDefs

/-!
# Node 72.8, `WallRay`: the parts

`WallMeet`: `WallRay` without the choice of the angle: the ray of the list may have ANY angle of the list. This is the random part. The right angle then follows from `InnerOpen`, since
a curve rides at one time for one angle only, up to turns (`Wry.ride_turn`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N72_7Fin (seam)

/-- **In each excursion of a wall a ray of the list runs along the bank**, in each frame whose window has the point; its angle is some angle of the sheets. -/
def WallMeet : Prop := ∀ p, Fit p → ∀ e : N72_2Fin.Frame, e.Good p → ∀ z : ℕ → ℂ, denseList hWin z →
  ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
    ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ r ∈ Ioo (0 : ℝ) c, (banks p x s).run r ∈ d.embed '' half →
      coneProjection ((banks p x s).run r) ∈ e.O → ∃ m n : ℤ, ∃ i, Runs p e x (ang p s m n) (z i) (banks p x s) r

end IGBlueprint.Lib.N72_8Fin
