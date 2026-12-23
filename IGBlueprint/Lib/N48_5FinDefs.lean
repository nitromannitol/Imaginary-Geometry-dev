import IGBlueprint.S48BlockData
import IGBlueprint.Lib.N68_3FinDefs
import IGBlueprint.Lib.N48_1FinReal
import IGBlueprint.Lib.N49_2FinNst

/-!
# Node 48.5: the statement, and the steps

`Statement` is the 48.5 of the shared main (`S48Reverse.lean`).

Inputs: 34.2, 34.3, 34.4, 35.3, and over the rooted filling `RF = N49_2Fin.rootFillN` the first clause of 51.3 and 68.3. Not used: 42.2,
49.4, 63.5, 68.2.

The proof: the tour of 51.3 for the empty word is the plain filling of 36.2 (`TreeStep`). Then 68.3 gives the order and the reversal.
* `PairStep`: for almost every pair of points the order of the plain filling is the rule of 36.2.
* `CellStep`: for two points of one fused cell the order of the tour is the rule (from the clause `nestedPlain` and the driver after the fusion).
* `TourStep`: two seeds of different cells. If the rule says that `z j` is before `z i`, then the tour says so. The order of the plain
  filling is total, so
  this direction is enough.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_5Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (pairedFill realCritical)
export IGBlueprint (plainFill)
export IGBlueprint.Lib.N36_2Fin (Prior Rule HA Open35_3)
export IGBlueprint.Lib.N34_5Fin (Open34_2 Open34_3 Open34_4)
export IGBlueprint (jordanFilling)
export IGBlueprint.Lib.N68_3Fin (treeFill tourInsertions toursBoundary)
export IGBlueprint (stoppedPrecedes stoppedFilling)

/-! ### The statement -/

section Rep

/-- **48.5**. -/
def Statement : Prop := ∀ (K : ℝ) (_hK : narrow K),
    realCritical K ∧ stoppedFilling K (criticalPair K) (pairedFill K) ∧
    stoppedFilling K .bare (plainFill K) ∧
    (∀ᵐ g ∂Word.bare.field K,
      ((plainFill K g).rev.map exchange) = pairedFill K (reverseSigned K g)) ∧
    (∀ᵐ g ∂(criticalPair K).field K,
      ((pairedFill K g).rev.map exchange) = plainFill K (reverseSigned K g))

end Rep

/-- The rooted filling with the clause `nestedPlain` (49.2, `N49_2Fin.n49_2_repaired`). -/
abbrev RF : N67_2Fin.Rooting := N49_2Fin.rootFillN

/-! ### The steps -/

/-- **The order of the plain filling is the rule**, for almost every pair of fixed points. -/
def PairStep : Prop := N49_2Fin.Steps → ∀ K, narrow K → ∀ᵐ p ∂HA.prod HA, ∀ᵐ g ∂Word.bare.field K,
  (Prior (plainFill K g) p.2 p.1 ↔ Rule K p.1 p.2 g)

/-- **Two points of one fused cell**: the order of the tour is the rule. The curve is a measurable graph, so that the null sets can be exchanged. -/
def CellStep : Prop := N36_2Fin.Steps → ∀ K, narrow K → ∀ G : HGraph, Measurable G → ∀ v ∈ H,
  (∀ᵐ g ∂Word.bare.field K, N67_2Fin.inserted RF (fusedAt K .bare g v) (G g) ∧ (G g).trace = closure half ∧ N36_2Fin.Once (G g) v) →
    ∀ᵐ w ∂HA, ∀ᵐ g ∂Word.bare.field K, pt w ∈ Fusion.cell (fusedAt K .bare g v) → (Prior (G g) w v ↔ Rule K v w g)

/-- **Two seeds of different cells.** -/
def TourStep : Prop := Open35_3 → N49_2Fin.Stm49_2 → ∀ K, narrow K → ∀ z, inHalf z → ∀ e : BoundaryList, e.good →
  ∀ᵐ g ∂Word.bare.field K, ∀ A : Curve, tourInsertions RF K .bare g e z A → A.denseVisits z → ∀ i j,
    pt (z j) ∉ Fusion.cell (fusedAt K .bare g (z i)) → Rule K (z i) (z j) g → Prior A (z j) (z i)

/-- **The tour for the empty word is the plain filling.** -/
def TreeStep : Prop := ∀ K, narrow K → ∀ G, toursBoundary RF K .bare G → G =ᵐ[Word.bare.field K] plainFill K

end IGBlueprint.Lib.N48_5Fin
