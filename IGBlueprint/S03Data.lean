import IGBlueprint.Chordal
import IGBlueprint.Lib.N3_1Assembly
import IGBlueprint.Lib.N3_2Left

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def backwards (μ : Measure Curve) := μ.map Curve.rev

/-- The prime-end assertion, its physical form in any closed chart,
and invariance under reversal and antiholomorphic exchange. -/
def AdjacentReversal (k a b : ℝ) : Prop :=
  backwards (adjLaw k a b) = inChart exchange (adjLaw k b a) ∧
  (∀ U x y f, ChordChart f U x y →
    backwards (inChart f (adjLaw k a b)) = inChart (f ∘ exchange) (adjLaw k b a)) ∧
  inChart antiExchange (backwards (adjLaw k a b)) = adjLaw k a b

end IGBlueprint
