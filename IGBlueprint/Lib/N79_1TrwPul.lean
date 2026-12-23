import IGBlueprint.Lib.N79_1FedStyTsa

/-!
# Second line of node 79.1: constants in pulled back fields

`pull_const`, `pull_shift`, `move_const`: a constant in the correction, in the field, and in the moved field of a ray, comes out as a shift.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Trw

open IGBlueprint

/-- A constant in the correction of a pullback. -/
theorem pull_const {U V : Window} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U))
    {g : ℂ → ℝ} (hg : ContinuousOn g (points V)) (u : ℝ) (h : Fld U) : pullAdd V f (fun z => g z + u) h = shift (pullAdd V f g h) u := by
  have h1 := N21_2Fin.pullAdd_shift (V := V) (U := U) hd hi hm hg (g' := fun z => g z + u) 0 (-u) (fun v _ => by ring) h
  rw [N25_2Pin.shift_zero] at h1
  rw [h1, zero_sub, neg_neg]

/-- A constant in the field of a pullback. -/
theorem pull_shift {U V : Window} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U))
    {g : ℂ → ℝ} (hg : ContinuousOn g (points V)) (u : ℝ) (h : Fld U) : pullAdd V f g (shift h u) = shift (pullAdd V f g h) u := by
  have h1 := N21_2Fin.pullAdd_shift (V := V) (U := U) hd hi hm hg (g' := g) u 0 (fun v _ => by ring) h
  rw [h1, sub_zero]

/-- The constant of a moved field. -/
theorem move_const {U V : Window} {z : ℂ} (hm : MapsTo (fun w => w + z) (points V) (points U)) (u : ℝ) (h : Fld U) :
    moveField V z u h = shift (moveField V z 0 h) u := by
  have h1 := pull_const (V := V) (U := U) (f := fun w => w + z) (differentiable_id.add_const _).differentiableOn (add_left_injective _).injOn
    hm (g := fun _ => 0) continuousOn_const u h
  simp only [zero_add] at h1
  exact h1

end IGBlueprint.Lib.N79_1Trw
