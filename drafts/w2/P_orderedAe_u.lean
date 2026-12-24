import IGBlueprint.Lib.N77_1FinHeld

/-! `ordered_ae` of the root of `opening` (node 78.1), proved over the data modules themselves. The words of 78.1 carry
their own copies of the definitions of `S77OrderedData` (identical text), so the two cannot be imported together:
`liftA`, `liftB` and the statement below are written word for word as in the words and the root. The proof is the
ordering of the held lifts from node 77.1. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

def liftA (x : DirectedPair) : Passage := heldLift x.1
def liftB (x : DirectedPair) : Passage := relativeLift (liftA x) x.2

/-- H(u), word for word as in the words of 78.1. -/
def SingleTips (P : Measure DirectedPair) (u : ℝ) : Prop :=
  ∀ᵐ x ∂P, ∀ r : ℚ, singleTip x.1 (u + r) ∧ singleTip (invertedReverse x.1) (u + r)

variable (p : PairParameters) (P : Measure DirectedPair)

theorem ordered_ae (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∀ᵐ x ∂P, orderedLifts (liftA x) (liftB x) x :=
  IGBlueprint.Lib.N77_1Fin.lifts_ordered p P hP

#print axioms ordered_ae

end IGBlueprint.E3
