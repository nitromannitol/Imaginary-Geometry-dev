import IGBlueprint.Lib.N60_4FinRnd

/-!
# Node 60.4: the lifted prefix at birth

`n60_4_of`: the statement of 60.4 (`Statement` in `N60_4FinDefs`), from 35.3, 47.2 and 59.1. 60.1, 60.2 and 60.3 are used
through their proofs. `n60_4_of_60_3`: the same from 35.3, 47.2 and the statement of 60.3 (59.1 is used only for 60.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 60.4**, conditional on 35.3, 47.2 and 60.3. -/
theorem n60_4_of_60_3 (h35 : N47_2Fin.Open35_3) (h47 : N47_2Fin.Statement)
    (h60 : ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
      ∀ᵐ g ∂w.field K, ∃ s T, perimeterWord (fusedAt K w g u) s T) :
    ∀ (K : ℝ) (w : Word) (u : ℂ) (L : Set Candidate), narrow K → w.branching K → u ∈ H → L.Countable → (∀ c ∈ L, c.valid K w) →
      ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
        (∃ s I T, oldLap d s I T) ∧ lateSides d (L ∪ radialComparisons K w u) :=
  statement_of h35 h47 h60

/-- **Node 60.4**, conditional on 35.3, 47.2 and 59.1. -/
theorem n60_4_of (h35 : N47_2Fin.Open35_3) (h47 : N47_2Fin.Statement)
    (h59 : ∀ (K : ℝ) (w : Word) (L : Set Candidate), 4 < K → w.branching K → L.Countable → (∀ d ∈ L, d.valid K w) →
      ∀ᵐ g ∂w.field K, ∀ d ∈ L, d.available K w g → ∀ e ∈ L, e.available K w g → ∀ s, sameTail K w g d e s) :
    ∀ (K : ℝ) (w : Word) (u : ℂ) (L : Set Candidate), narrow K → w.branching K → u ∈ H → L.Countable → (∀ c ∈ L, c.valid K w) →
      ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
        (∃ s I T, oldLap d s I T) ∧ lateSides d (L ∪ radialComparisons K w u) :=
  n60_4_of_60_3 h35 h47 (N60_3Fin.n60_3_of h35 h47 h59)

end IGBlueprint.Lib.N60_4Fin
