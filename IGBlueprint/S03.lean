import IGBlueprint.Chordal
import IGBlueprint.Lib.N3_1Assembly
import IGBlueprint.Lib.N3_2Left

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! §3. Independent holomorphic substitution and reversal.
A self-map is specified on the open disk and zero-padded off the disk. -/

abbrev DiscSelf := {f : ℂ → ℂ // DifferentiableOn ℂ f D ∧ MapsTo f D D ∧
  f 0 = 0 ∧ ∃ a : ℝ, 0 < a ∧ deriv f 0 = (a : ℂ) ∧ ∀ z ∉ D, f z = 0}

def compositionLaw (μ ν : Measure DiscSelf) : Measure (ℂ → ℂ) :=
  (μ.prod ν).map fun fg => fg.1.val ∘ fg.2.val

/-- 3.1. No univalence assumption. The two independent inputs have
the product measure, with the outer map listed first. -/
theorem n3_1 (μ ν μ' ν' : Measure DiscSelf)
    (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν)
    (hμ' : IsProbabilityMeasure μ') (hν' : IsProbabilityMeasure ν')
    (h : compositionLaw μ ν = compositionLaw μ' ν') :
    (μ = μ' → ν = ν') ∧ (ν = ν' → μ = μ') := by
  exact IGBlueprint.Lib.N3_1.cancel μ ν μ' ν' h

def backwards (μ : Measure Curve) := μ.map Curve.rev

/-- The prime-end assertion, its physical form in any closed chart,
and invariance under reversal and antiholomorphic exchange. -/
def AdjacentReversal (k a b : ℝ) : Prop :=
  backwards (adjLaw k a b) = inChart exchange (adjLaw k b a) ∧
  (∀ U x y f, ChordChart f U x y →
    backwards (inChart f (adjLaw k a b)) = inChart (f ∘ exchange) (adjLaw k b a)) ∧
  inChart antiExchange (backwards (adjLaw k a b)) = adjLaw k a b

/-- 3.2. IG II, Theorem 1.1. -/
theorem n3_2 (k a b : ℝ) (hk : flowing k) (ha : -2 < a) (hb : -2 < b) :
    AdjacentReversal k a b := by
  exact Lib.N3_2.adjacentReversal_of_invariance hk.1 (Lib.N3_2.reversed_adjacent hk ha hb)

end IGBlueprint
