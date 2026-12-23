import IGBlueprint.Lib.N34_4RoomLines
import IGBlueprint.Lib.N34_4LineRun

/-! # Node 34.4: the last time of the initial stretch of a curve in a closed room -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Bornology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib

/-- The stretch of `c` in the closed room of `m` with logarithm `l` about `z` cannot be continued
past time `s`. -/
def LastIn (z : ℂ) (c : Curve) (m : Lens) (s : ℝ) (l : ℝ → ℂ) : Prop :=
  ∀ s' > s, s' ≤ 1 → ∀ l' : ℝ → ℂ, ContinuousOn l' (Icc 0 s') → EqOn l' l (Icc 0 s) →
    ¬ ∀ r ∈ Icc 0 s', l' r ∈ closure (points m.dom) ∧ c.run r = pt (z + Complex.exp (l' r))

end IGBlueprint.Lib.N34_4
