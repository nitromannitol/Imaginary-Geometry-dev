import IGBlueprint.Derivatives

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! Remote perturbations, stopped laws and the simultaneous two-end germ. -/

structure Boxes where
  n : ℕ
  x : Fin n → ℝ
  r : Fin n → ℝ

namespace Boxes

def valid (L : Boxes) : Prop :=
  (∀ i, 0 < L.r i ∧ L.r i < |L.x i|) ∧
  ∀ i j, i ≠ j → L.r i + L.r j < |L.x i - L.x j|

def union (L : Boxes) : Region :=
  {p ∈ closure half | p ≠ pole ∧ ∃ i, ‖value p - (L.x i : ℂ)‖ ≤ L.r i}

def confined (L : Boxes) (w : Word) (δ : ℝ) : Prop :=
  ∀ x ∈ w.marks, ∀ i, |x - L.x i| ≤ L.r i → |x - L.x i| ≤ δ * L.r i

def comparison (L : Boxes) (w v : Word) (δ : ℝ) : Prop :=
  L.valid ∧ 0 ≤ δ ∧ δ ≤ 1/4 ∧ w.ready ∧ v.ready ∧ L.confined w δ ∧ L.confined v δ ∧
  (∀ s, w.cum s 0 = v.cum s 0) ∧
  ∀ (s : Side) (x : ℝ), x ∈ s.ray → realPt x ∉ L.union → w.cum s |x| = v.cum s |x|

def stopped (L : Boxes) (q : ℝ) (w : Word) :=
  (chordal q w).map (fun c => c.through L.union)

end Boxes

def stubs (r : ℝ) (p : Curve × Curve) := (p.1.stub r,p.2.stub r)

def twoEnds (μ : Measure Curve) := μ.map fun c => (c,c.rev)

def JointGerm (μ : Measure (Curve × Curve)) (A : Set (Curve × Curve)) : Prop :=
  ∀ r : ℝ, 0 < r → Known μ (observed (stubs r)) A

def ZeroOne {X : Type} [MeasurableSpace X] (P : Measure X) (A : Set X) : Prop :=
  P A = 0 ∨ P A = 1

def EndTrivial (μ : Measure Curve) : Prop :=
  ∀ A, JointGerm (twoEnds μ) A → ZeroOne (twoEnds μ) A

def endReference (k : ℝ) (w : Word) : Measure (Curve × Curve) :=
  (adjLaw k (w.cum .left 0) (w.cum .right 0)).prod
    (inChart exchange (adjLaw k (w.total .right) (w.total .left)))

def CommonGerm (P Q : Measure (Curve × Curve)) : Prop :=
  ∀ A, JointGerm (P + Q) A → P A = Q A ∧ ZeroOne P A

def CommonPart {X : Type} [MeasurableSpace X] (P Q : Measure X) : Prop :=
  ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ ≪ P ∧ μ ≪ Q

end IGBlueprint
