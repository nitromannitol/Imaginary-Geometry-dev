import IGBlueprint.Lib.PrintedR4AHalfDefs
import IGBlueprint.Lib.PrintedR4AHalfFlat
import IGBlueprint.Lib.PrintedR4AHalfInOut
import IGBlueprint.Lib.PrintedR4AHalfRoom

/-!
# Half discs at real points: the pieces of the proof

`exists_flat` (from `PrintedR4AHalfFlat`): near a real point at which the data do not change, the field with a
singularity carries a field with constant boundary data whose lines are the lines of the given field, as long as
these stay in the half ball.
`room_ball` (from `PrintedR4AHalfRoom`): the part of the half-plane which the line over `p` cuts off at `p`.
`no_in_out`: a line from inside does not go into a component of the complement of the line over `p` and out again.

**Signs.** The singular part is `-α arg - β log`. In a half ball below the height of `z` the principal argument of
`w - z` is continuous, with values in `(-π, 0)`. A line which starts with the logarithm `u` has there the argument
`arg + 2πN`, where `2πN = u.im - arg (exp u)`. So it is a line of the field on the principal branch, of the angle
`θ - 2πNα/χ`, which is `branchAngle`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.HalfDisc

/-- **Not in and out again.** `E` is the line of angle `θ'` from `x` up to a time at which it is on the real line,
and `C` a component of the half-plane off `E`. A line from an inner point, whose angle differs from `θ'` by no
multiple of `2π`, is not outside the closure of `C`, later in `C`, and later outside the closure again. -/
theorem no_in_out (k c θ' φ : ℝ) (hk : flowing k)
    (hv : c + θ' * chi k ∈ Ioo (-lam k) (lam k - π * chi k)) (hφ : ∀ n : ℤ, φ - θ' ≠ n * (2 * π))
    (x : ℝ) (q : ℂ) (hq : q ∈ points hWin) :
    ∀ᵐ g ∂(flat c).law, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, ((flat c).line k x θ' g).run t = realPt y →
      ∀ w ∈ points hWin \ wall k c θ' x t g,
        let C := connectedComponentIn (points hWin \ wall k c θ' x t g) w
        let L := innerLine k c φ q g
        ¬ ∃ s₁ ∈ L.I, ∃ s₂ ∈ L.I, ∃ s₃ ∈ L.I, s₁ < s₂ ∧ s₂ < s₃ ∧
          L.pos s₁ ∉ closure C ∧ L.pos s₂ ∈ C ∧ L.pos s₃ ∉ closure C := by
  filter_upwards [no_in_out_run k c θ' φ hk hv hφ x q hq] with g h t ht y hy w _
  exact h t ht y hy w

end IGBlueprint.PrintedIV.HalfDisc
