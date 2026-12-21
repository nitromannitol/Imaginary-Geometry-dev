import IGBlueprint.S29Cones

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def contactDimension (k Δ : ℝ) :=
  let s := Δ/lam k
  2 - (s+k/2)*(s+4-k/2)/(2*k)

/-- Harmonic measure at every interior point has the same
null sets. Test by Lebesgue measure in any incident half-plane
chart, keeping the two sides separate. -/
def Passage.harmonicNull (a : Passage) (E : Set ℂ) :=
  ∀ U f, Extended f half U →
    (U ⊆ pt '' a.above ∨ U ⊆ pt '' a.below) →
    volume {x : ℝ | f (realPt x) ∈ pt '' E} = 0

def dimensionLaw (k : ℝ) (a b : Passage) :=
  let Δ := a.offset - b.offset
  let E := range a.pos ∩ range b.pos
  a.harmonicNull E ∧ b.harmonicNull E ∧
    (2*lp k ≤ Δ → E = ∅) ∧
    (Δ < 2*lp k → ∀ I J : Set ℝ, IsOpen I → IsOpen J →
      let F := a.pos '' I ∩ b.pos '' J
      F.Nonempty → dimH (Complex.exp '' F) = ENNReal.ofReal (contactDimension k Δ))

/-- 52.1. Heights are minus the passage offsets. The deck
indices may select two translates of a single physical ray.
Taking both open sets equal to univ gives the global assertion. -/
theorem n52_1 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ, θ 0*p.σ+i*p.r < θ 1*p.σ+j*p.r →
      dimensionLaw p.q (sheets p (θ 0) (γ x 0) i) (sheets p (θ 1) (γ x 1) j) := by
  sorry

end IGBlueprint
