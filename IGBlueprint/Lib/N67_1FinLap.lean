import IGBlueprint.Lib.N67_1FinDefs

/-!
# Node 67.1: the lap rule, corrected

`N67_1Fin.LapRule` says that the banks miss the outward point `0` at all inner times. This is false for some branching words, for example `K = 6` and
`w = ⟨[(0, -3/2)], [(0, 3/2)]⟩`: one weight is at most `K/2 - 4`, the other at least `K/2 - 2`, and the bank can run along the real line through `0`. `LapRule'` is `LapRule` without this clause. The words of 67.1 have both cumulative weights below `K/2 - 2`; for them the banks miss `0`, but this is proved
from the radial path in the inward half-plane and is no part of the rule.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (clean)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Fusion (parentArm joined)

/-- **The local description of the banks at real points, with the lap.** `t` is a time of the lift `joined d s`, `t'` the time of its image. -/
def LapRule' : Prop := ∀ K : ℝ, narrow K → ∀ C : Set Sample, Carrier (dual K) C → ∀ w : Word, w.branching K → ∀ u ∈ H,
  ∀ᵐ g ∂w.field K, ∀ s : Side, ∀ t ∈ Ioo (0 : ℝ) 1,
    let J := joined (fusedAt K w g u) s
    coverOut u (J.run t) ≠ pole ∧
    ∀ t' ∈ Ioo (0 : ℝ) 1, (parentArm (fusedAt K w g u) s).part 0 t' = (J.part 0 t).map (coverOut u) →
      ∀ y : ℝ, coverOut u (J.run t) = realPt y → ∃ (m : ℕ) (σ : Side),
        RealTurn C K (clean (w.outerSteps K)) s g (parentArm (fusedAt K w g u) s) t' y m σ ∧
        σ.sign * lapOf (J.run t) ∈ Ioo (-(m + 1 : ℝ)) (-m)

end IGBlueprint.Lib.N67_1Fin
