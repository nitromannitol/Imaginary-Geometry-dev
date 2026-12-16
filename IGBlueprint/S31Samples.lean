import IGBlueprint.S31Nets
import IGBlueprint.Lib.N31_4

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

/-- 31.3. w is arbitrary in the determination statement. Use
all dyadic seeds for the simultaneous comparison of local heights. -/
theorem n31_3 (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ) (z w : ℕ → ℂ)
    (a : TreeSample U Ω) (ha : a.valid P m k θ z w) :
    Recovers P (a.observedAt z) (a.additional w) ∧
    (range w = dyadicSeeds U → ∀ b : TreeSample U Ω, b.valid P m k θ z w →
      a.observedAt z =ᵐ[P] b.observedAt z → ∀ᵐ x ∂P, a.heightTest b w k x) := by
  sorry

/-- 31.4. A random constant, with arbitrary dependence on the fields. -/
theorem n31_4 (P : Measure Ω) (m : ℂ → ℝ) (hu : properMean U m)
    (h g : Ω → Fld U) (hh : GFF P h m) (hg : GFF P g m)
    (hc : ∀ᵐ x ∂P, ∃ c, h x = shift (g x) c) :
    h =ᵐ[P] g := by
  exact Lib.N31_4.pinning P m hu h g hh hg hc

end IGBlueprint
