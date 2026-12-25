import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib

/-!
# Words for the uniform test estimate (text §3.2, proof of 3.1, "We justify pathwise the passage to
arbitrary charts")
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A3

/-- `g` is a **bump of size `r` and height `A` at `z`**: it vanishes off the closed disk `B̄(z, r)`,
`|g| ≤ A`, and `g` is Lipschitz with constant `A / r`. In the coordinate `(w - z)/r` this is a function
on the unit disk with `C¹` norm at most `A`. -/
structure IsBump (z : ℂ) (r A : ℝ) (g : ℂ → ℝ) : Prop where
  supp : ∀ w, r < ‖w - z‖ → g w = 0
  bdd : ∀ w, |g w| ≤ A
  lip : ∀ w w', |g w - g w'| ≤ A / r * ‖w - w'‖

/-- **The uniform test estimate for one field** `h` on `V` (a deterministic property of `h`): one
constant `C` such that `|(h, ψ)| ≤ C A r^{3/2}` for all tests `ψ` of `V` which are bumps of size `r` and
height `A`, at all places `z` with `B(z, 2r) ⊆ U`, for all `r` and `A` simultaneously. `U` is `V`, or the
double of the half-disk `V`; then `z` may be on the flat side or below it. -/
def UnifTest {V : Window} (U : Window) (h : Fld V) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : Test V) (z : ℂ) (r A : ℝ), 0 < r → Metric.ball z (2 * r) ⊆ points U →
    IsBump z r A ψ → |h ψ| ≤ C * A * r ^ (3 / 2 : ℝ)

end MoT.S03A3
