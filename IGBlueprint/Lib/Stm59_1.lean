import IGBlueprint.S59SideData
import IGBlueprint.RadialCover

/-! The statement of node 59.1 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 59.1. -/
abbrev n59_1 : Prop :=
  ∀ (K : ℝ) (w : Word) (L : Set Candidate)
    (hK : 4 < K) (hw : w.branching K)
    (hc : L.Countable) (hl : ∀ d ∈ L, d.valid K w),
    ∀ᵐ g ∂w.field K, ∀ d ∈ L, d.available K w g →
      ∀ e ∈ L, e.available K w g → ∀ s, sameTail K w g d e s

end IGBlueprint.Lib.Stm
