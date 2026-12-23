import IGBlueprint.Lib.N77_0FinPair

/-!
# Node 77.5

`n77_5_top : Stm77_5`, the exact text of the frozen node, without hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_0Fin

open IGBlueprint

/-- The text of node 77.5. -/
def Stm77_5 : Prop := ∀ (p : PairParameters) (_ : p.good) (P : Measure DirectedPair)
    (_ : OrderedResampling p P) (F : DirectedPair → ℝ) (_ : commonVariable P F),
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let R := P.restrict {x | singleEnds x.1 s t}
      Recovers R (fun x => retainedPair x.1 s t) F

/-- **Node 77.5.** -/
theorem n77_5_top : Stm77_5 := fun p hp P hP F hf => Root775.n77_5_root Root775.rayWords p hp P hP F hf

end IGBlueprint.Lib.N77_0Fin
