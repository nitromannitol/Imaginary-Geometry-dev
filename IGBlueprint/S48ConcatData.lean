import IGBlueprint.LowConcat
import IGBlueprint.S48ClosingData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def ordinaryCells (K : ℝ) (u : ℂ) :=
  let p := Seed.flow (dual K) 0 0
  let q := p.exteriorSeed K
  let P := wpField p.r
  let F := fun h : WPField p.r => reduceField p.r (moveField ⊤ u 0 h.rep)
  let H₀ := exteriorCoordinate p K ∘ F
  let e := planeVersion q ∘ H₀
  occupiedLow K p ∧
    q.ρ = K-6 ∧ q.b = 0 ∧ q.r = period p.q ∧
    HasLawOn P F P ∧ HasLawOn P (fun h => (e h,H₀ h)) (entrance q) ∧
    ∀ᵐ h ∂P,
      let X := lowStrip K p (F h).rep
      (∃ j, ((e h).logInward j).packedPath = X) ∧
      (e h).path.map (translate u ∘ invert) = X.map (translate u ∘ expPacked)

def lowWordClosure (K : ℝ) (p : Seed) :=
  ∀ D : PlaneDictionary, D.dense p rationalAngles →
    ∀ᵐ x ∂wpField p.r,
      let h := x.rep
      let X := lowStrip K p h
      X.trace = strictRanges D p h ∧ X.trace = gapRanges K p h ∧
        (X.map expPacked).trace = strictPhysical D p h

end IGBlueprint
