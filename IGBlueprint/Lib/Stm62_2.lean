import IGBlueprint.S62JumpsData

/-! The statement of node 62.2 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 62.2. -/
abbrev n62_2 : Prop :=
  ∀ (k θ : ℝ) (z : ℂ) (b : Steps) (hk : k ∈ Ioo 2 4)
    (hz : z ∈ H) (hb : b.valid),
    let A := fun h => (⟨k,θ,b,z,h⟩ : Arrival)
    (b.level → ∀ᵐ h ∂b.law, (A h).landed) ∧
    ∀ (l r c : ℝ) (n : ℤ), l < r → Disjoint (Ioo l r) (b.changes : Set ℝ) →
      (∀ x ∈ Ioo l r, b.value x + θ*chi k = c) → jumpWindow k c n →
      0 < b.law {h | (A h).x ∈ Ioo l r ∧ (A h).marked n}

end IGBlueprint.Lib.Stm
