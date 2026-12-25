import Mathlib

/-! # Lifts of a curve in the logarithmic domain and the passages of a path through them -/

set_option autoImplicit false

open Set Filter Topology

namespace IGBlueprint.R4AOff

/-- `w` can be joined, off the set `G`, to a point outside the disc of radius `δ` whose height satisfies `S`. -/
def Side (h δ : ℝ) (G : Set ℂ) (S : ℝ → Prop) (w : ℂ) : Prop :=
  ∃ p : ℂ, -h < (Complex.exp p).im ∧ Real.log δ ≤ p.re ∧ S p.im ∧
    JoinedIn ({u : ℂ | -h < (Complex.exp u).im} \ G) p w

/-- The lift number `j` of the curve. -/
def liftSet (v : ℝ → ℂ) (j : ℤ) : Set ℂ :=
  (fun t : ℝ => v t + (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) '' Set.Ioi (0:ℝ)

/-- Between the times `x` and `y` the path `u` goes from one side of the lift `j` to the other. -/
def Passes (h δ A B : ℝ) (v u : ℝ → ℂ) (j : ℤ) (x y : ℝ) : Prop :=
  let below := Side h δ (liftSet v j) (fun s => s < A + 2 * Real.pi * j)
  let above := Side h δ (liftSet v j) (fun s => B + 2 * Real.pi * j < s)
  (below (u x) ∧ above (u y)) ∨ (above (u x) ∧ below (u y))

end IGBlueprint.R4AOff
