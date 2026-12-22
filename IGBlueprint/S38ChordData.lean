import IGBlueprint.S17CutData
import IGBlueprint.S36JordanData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Visit counts always refer to the directed clock, so two visits
through a pinch count separately. Half-plane coordinates separate
all prime ends of the original domain. -/

def Curve.maxVisits (c : Curve) (V : Region) (m : ℕ) :=
  (∀ x ∈ V, c.visits x ≤ m) ∧ ∃ x ∈ V, c.visits x = m

def Curve.repetitions (c : Curve) (A : Region) := A ∩ c.multiple

def Curve.chordCounts (c : Curve) (U : Region) (f : SphereMap) :=
  let S := c.repetitions (frontier U)
  S.Countable ∧ (∀ x ∈ S, c.visits x = 2) ∧
  (∀ e, bank f e ⊆ closure (S ∩ bank f e)) ∧
  c.maxVisits U 3 ∧ {x ∈ U | c.visits x = 3}.Countable

def nullShore (f : SphereMap) (A : Region) :=
  volume {x : ℝ | f (realPt x) ∈ A} = 0

end IGBlueprint
