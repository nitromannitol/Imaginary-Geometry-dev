import IGBlueprint.Lib.N7_4FinBT
import IGBlueprint.Lib.N7_4FinMKC

/-!
# Node 7.4: the pair laws

`hasPair`: for every ordinary parameter and both sides the pair laws hold. With `N7_4Final.n7_4_of` this is the
frozen statement of node 7.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib

variable {k : ℝ} {s : Side} {w : Word}

/-- The mean after both cuts is measurable in the two pieces. -/
theorem exK (hk : ordinary k) (h : St k s w 0) {R : ℝ} (hR : 0 < R) (hA : OkA k s w R) : ExK k s w R := by
  refine fun Ψ hΨ hΨ1 K₀ hK => exists_K hk (local41 hk) h hR hA.ok₁ hA.ok₂ hA.st₁ ?_ hΨ hΨ1 hK
  filter_upwards [hA.st₁, hA.fcl, hA.cl₂] with a h1 h2 h3
  exact y_state hk h1.1.le h1.2 h2.1 h2.2 h3

/-- **The pair laws hold**, for every ordinary parameter and both sides. -/
theorem hasPair (k : ℝ) (hk : ordinary k) (s : Side) : HasPair k s :=
  hasPair_of_exK hk (fun _ _ h _ hR hA => exK hk h hR hA) s

end IGBlueprint.Lib.N7_4Fin
