import IGBlueprint.Lib.N24_5D
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N21_2Unique
import IGBlueprint.RayFamilies

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- The chart move at the plane seed adds its constant to the field. -/
theorem moveField_plane_zero (d : ℝ) (h : PlaneField) : moveField ⊤ 0 d h = shift h d := by
  have hchart : (fun w : ℂ => w + 0) = fun w => 1 * w := by funext w; simp
  unfold moveField
  rw [hchart]
  refine N21_2.field_ext fun φ => ?_
  have hp : N24_5.push (a := (1 : ℂ)) one_ne_zero φ = φ := by
    refine TestFunction.ext fun w => ?_
    rw [N24_5.push_apply]
    simp
  rw [N24_5.pullAdd_scale_apply one_ne_zero, hp, N21_2.shift_apply]


end IGBlueprint.Lib.N29_1
