import IGBlueprint.S03Data
import IGBlueprint.Bichords
import IGBlueprint.S01

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def planeSlitLaw (k l r : ℝ) (c : Curve) (μ : Measure Curve) :=
  ∃ U f, IsComp c.traceᶜ U ∧ ChordChart f U (pt 0) pole ∧ μ = inChart f (adjLaw k l r)

def AlternatingPlaneChords (k l r : ℝ) (μ : Measure (Curve × Curve)) :=
  IsProbabilityMeasure μ ∧
  (∀ᵐ z ∂μ, ∀ c ∈ ({z.1,z.2} : Set Curve), c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) ∧
  Conditional μ Prod.snd Prod.fst (planeSlitLaw k l r) ∧
  Conditional μ Prod.fst Prod.snd (planeSlitLaw k r l)

def reciprocalReverse (c : Curve) := c.rev.map antiExchange

end IGBlueprint
