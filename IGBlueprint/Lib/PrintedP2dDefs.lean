import IGBlueprint.CompactExits

/-!
# The values of a conditional mean on the line

In a domain the conditional mean off the line is the grounded mean of the seed. It differs from the
mean of the seed in the plane by a function which tends to `0` at every point of the line. So the
values on the line are those of the plane mean.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

/-- `M` is, off the line up to time `s`, a harmonic function whose values on the line are those of
the plane mean of the seed. -/
def CurveValues (e : PlaneRay) (p : Seed) {U : Window} (s : ℝ) (M : Fld U) : Prop :=
  ∃ g : ℂ → ℝ, Harmonic (points U \ e.trace s) g ∧ Represents M (points U \ e.trace s) g ∧
    ∀ w ∈ e.trace s,
      Tendsto (fun y => g y - e.mean p s y) (𝓝[points U \ e.trace s] w) (𝓝 0)

end IGBlueprint.PrintedIV
