import IGBlueprint.S73ChangesData
import IGBlueprint.S53DualData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def ordinaryReverse (q ρ μ : ℝ) :=
  let P := wpTrace q ρ μ
  P.map invertedReverse = P ∧
    P.map (conjugateCurve ∘ invertedReverse) = wpTrace q ρ (-μ)

def slitCrossRatio (e : PlaneRay) (n : ℕ) (R : ℝ) :=
  let A := e.path
  let p := A.run (A.firstRadius (Real.exp (-(n : ℝ))/8))
  let b := A.run (A.lastRadius (8*Real.exp n))
  ∃ (f : SphereMap) (p₁ p₂ b₁ b₂ : ℂ),
    Extended f disc A.traceᶜ ∧
    (∀ z ∈ ({p₁,p₂,b₁,b₂} : Set ℂ), z ∈ frontier D) ∧
    (∃ θ₁ θ₂ θ₃ θ₄ : ℝ, p₁ = cis θ₁ ∧ p₂ = cis θ₂ ∧ b₁ = cis θ₃ ∧ b₂ = cis θ₄ ∧
      θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * π) ∧
    f (pt p₁) = p ∧ f (pt p₂) = p ∧ p₁ ≠ p₂ ∧
    f (pt b₁) = b ∧ f (pt b₂) = b ∧ b₁ ≠ b₂ ∧
    R = ‖p₁-p₂‖*‖b₁-b₂‖/(‖p₁-b₁‖*‖p₂-b₂‖)

def PlaneRay.seedAccess (e : PlaneRay) (t : ℝ) :=
  Classical.epsilon fun z : ℂ => z ∈ frontier D ∧ e.inv t (pt z) = pt 0

end IGBlueprint
