import IGBlueprint.Lib.N60_3FinRnd

/-!
# Node 60.3: Jordan perimeter of one color

`n60_3_of`: the statement of 60.3 (`Statement` in `N60_3FinDefs`), from 35.3, 47.2 and 59.1.
60.1 and 60.2 are used through their proofs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 60.3**, conditional on 35.3, 47.2 and 59.1. -/
theorem n60_3_of (h35 : N47_2Fin.Open35_3) (h47 : N47_2Fin.Statement)
    (h59 : ∀ (K : ℝ) (w : Word) (L : Set Candidate), 4 < K → w.branching K → L.Countable → (∀ d ∈ L, d.valid K w) →
      ∀ᵐ g ∂w.field K, ∀ d ∈ L, d.available K w g → ∀ e ∈ L, e.available K w g → ∀ s, sameTail K w g d e s) :
    ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
      ∀ᵐ g ∂w.field K, ∃ s T, perimeterWord (fusedAt K w g u) s T :=
  statement_of_steps randomStep rootStep finishStep h35 h47 h59

end IGBlueprint.Lib.N60_3Fin
