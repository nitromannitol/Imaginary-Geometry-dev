import IGBlueprint.Lib.N60_1FinAsm

/-!
# Node 60.1: exposed arcs at first fusion

`n60_1_of`: the statement of 60.1 (`Statement` in `N60_1FinDefs`), from 35.3 and 47.2.
34.4 and 42.2 are not used; of 51.1 only the proved step `MarkStep` is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 60.1**, conditional on 35.3 and 47.2. -/
theorem n60_1_of (h35 : N47_2Fin.Open35_3) (h47 : N47_2Fin.Statement) :
    ∀ (K : ℝ) (w : Word) (z : SeedList), narrow K → w.branching K → Set.range z ⊆ H →
      ∀ᵐ g ∂w.field K, ∀ i, exposedShore (fusedAt K w g (z i)) (radialComparisons K w (z i)) :=
  statement_of h35 h47

end IGBlueprint.Lib.N60_1Fin
