import IGBlueprint.Updates
import IGBlueprint.S03Data

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def approaches (x h : ℝ) : Set Curve :=
  {c | (c.finiteTrace ∩ Metric.ball (x : ℂ) (h * |x|)).Nonempty}

def CapPower (k B r remote a C : ℝ) : Prop :=
  ∀ w : Word, w.ready →
    (∀ z, 0 ≤ z → w.cum .left z ≤ B) →
    ∀ x : ℝ, 0 < x →
    (∀ z ∈ Ico 0 (2*x), r ≤ w.cum .right z) →
    (∀ z, 2*x ≤ z → remote ≤ w.cum .right z) →
    ∀ h ∈ Ioo (0 : ℝ) (1/8), (chordal k w).real (approaches x h) ≤ C * h^a

def Profile.ordinaryCriterion (p : Profile) (k : ℝ) : Prop :=
  (0 < p.mass k ↔ p.endsOK) ∧ (0 < p.mass k → p.ordinaryLaw k = p.Q k) ∧
  (p.mass k = 1 → chordal k (p.actual k) = p.Q k)

def Profile.transports (p : Profile) (k : ℝ) : Prop :=
  reverseLaw (p.Q k) = p.turned.Q k ∧
  ∀ U x y f, StripChart f U x y →
    backwards (inChart f (p.Q k)) = inChart (f ∘ exchange) (p.turned.Q k)

def Profile.finiteTilt (p : Profile) (k : ℝ) : Prop :=
  IsTilt (p.Q k) (p.reference k) (p.density k) ∧ IsProbabilityMeasure (p.Q k)

end IGBlueprint
