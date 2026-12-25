import IGBlueprint.Lib.PrintedP16CurveEndMarkov

/-! # The conditional mean at a time which may be infinite: the definitions -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric

/-- The conditional mean of the field given the curve up to a time which may be infinite. At the
time infinity it is the limit of the means at the finite times. -/
def meanUpTo (p : Seed) (e : PlaneRay) (T : EReal) (w : ℂ) : ℝ :=
  if T = ⊤ then limUnder atTop (fun t : ℝ => e.mean p t w) else e.mean p T.toReal w

/-- Clauses (a) to (c) at a time `τ` of the curve, finite or not, for the field `M` of the Markov
property: at the time infinity the conditional mean converges at every point off the curve; the
function `meanUpTo` is harmonic off the curve up to the time `τ`; and `M` is this function there,
up to one integer multiple of the period. -/
def MeanRepresented (p : Seed) (J : Measure (PlanePair p)) (τ : PlaneRay → EReal)
    (M : PlanePair p → PlaneField) : Prop :=
  ∀ᵐ x ∂J,
    (τ x.1 = ⊤ → ∀ w ∈ outsideUpTo x.1 ⊤,
      Tendsto (fun t : ℝ => x.1.mean p t w) atTop (𝓝 (meanUpTo p x.1 ⊤ w))) ∧
    Harmonic (outsideUpTo x.1 (τ x.1)) (meanUpTo p x.1 (τ x.1)) ∧
    ∃ n : ℤ, Represents (M x) (outsideUpTo x.1 (τ x.1))
      (fun w => meanUpTo p x.1 (τ x.1) w + n * p.r)

end IGBlueprint.PrintedIV
