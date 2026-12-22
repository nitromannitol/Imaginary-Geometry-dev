import IGBlueprint.S62JumpsData
import IGBlueprint.Lib.N62_1Fin
import IGBlueprint.Lib.N62_2Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 62.1. The hypotheses of the first assertion constrain the
radial profile. The calculation for an ordinary incoming passage
only requires a regular finite landing. -/
theorem n62_1 (K : ℝ) (hK : narrow K) :
    let k := dual K
    (∀ w : Word, w.returnRange K → ∀ u ∈ H, ∀ᵐ g ∂w.field K,
      circleNull ((radialPath K w u g).trace ∩ unitCircle)) ∧
    ∀ b : Steps, b.valid → ∀ z ∈ H, ∀ θ : ℝ, ∀ᵐ h ∂b.law,
      let a : Arrival := ⟨k,θ,b,z,h⟩
      a.regularHit → a.jumpLaw := by
  exact Lib.N62_1Fin.statement K hK

/-- 62.2. The interval and landing integer are fixed before
sampling. No conditioning on landing at an individual point. -/
theorem n62_2 (k θ : ℝ) (z : ℂ) (b : Steps) (hk : k ∈ Ioo 2 4)
    (hz : z ∈ H) (hb : b.valid) :
    let A := fun h => (⟨k,θ,b,z,h⟩ : Arrival)
    (b.level → ∀ᵐ h ∂b.law, (A h).landed) ∧
    ∀ (l r c : ℝ) (n : ℤ), l < r → Disjoint (Ioo l r) (b.changes : Set ℝ) →
      (∀ x ∈ Ioo l r, b.value x + θ*chi k = c) → jumpWindow k c n →
      0 < b.law {h | (A h).x ∈ Ioo l r ∧ (A h).marked n} := by
  exact Lib.N62_2Fin.n62_2 k θ z b hk hz hb

end IGBlueprint
