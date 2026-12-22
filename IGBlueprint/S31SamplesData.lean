import IGBlueprint.S31NetsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Comparing two samples. Equality of directed geometric observations
is the only coupling condition needed here. In particular the same
tests apply to conditional samples given a larger observation. -/

variable {Ω : Type} [MeasurableSpace Ω] {U : Window}

structure TreeSample (U : Window) (Ω : Type) where
  field : Ω → Fld U
  dense : Ω → ℕ → Ray
  extra : Ω → ℕ → Ray

namespace TreeSample

def valid (a : TreeSample U Ω) (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ) (z w : ℕ → ℂ) :=
  properMean U m ∧ denseList U z ∧
  SameField (.proper U m) k P z (fun _ => θ) a.field a.dense ∧
  SameField (.proper U m) k P w (fun _ => θ) a.field a.extra

def observedAt (a : TreeSample U Ω) (z : ℕ → ℂ) (x : Ω) :=
  geometries U z (a.dense x)

def additional (a : TreeSample U Ω) (w : ℕ → ℂ) (x : Ω) :=
  geometries U w (a.extra x)

def bankIndex (a : TreeSample U Ω) (w : ℕ → ℂ) (x : Ω) (j : ℕ) :=
  Ray.indices (around U (w j)) (a.extra x j) 0

def heightTest (a b : TreeSample U Ω) (w : ℕ → ℂ) (k : ℝ) (x : Ω) :=
  let J := a.bankIndex w x - b.bankIndex w x
  ∀ (o : ℂ) (r : ℝ), 0 < r → Metric.ball o r ⊆ points U →
    ∀ c : ℤ, (∀ j, w j ∈ Metric.ball o r → J j = c) →
      Represents (a.field x - b.field x) (Metric.ball o r) (fun _ => period k*c)

end TreeSample

end IGBlueprint
