import IGBlueprint.S29ConesData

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

end IGBlueprint
