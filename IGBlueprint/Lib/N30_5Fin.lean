import IGBlueprint.Lib.Stm30_5
import IGBlueprint.Lib.N30_5FinTop2
import IGBlueprint.Lib.N30_5FinMix
import IGBlueprint.Lib.N30_4Fin
import IGBlueprint.Lib.N30_4FinOwGEnd

/-!
# Node 30.5

`n30_5_of`: the frozen node from the step `OwnGraph` of node 30.4; `n30_5`: the node itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint

/-- **Node 30.5 from `OwnGraph`.** -/
theorem n30_5_of (hG : ∀ {n : ℕ} (d : Survey n), N30_4Fin.OwnGraph d) : IGBlueprint.Lib.Stm.n30_5 := by
  intro n m Ω _ d P r hr he
  refine n30_5_of_three (fun {_ _ _} _ {_} => N30_4Fin.n30_4_of hG) (N30_4Fin.startsMeas _)
    (N30_4Fin.ownStops_of (N30_4FinOwR.ownRight _) (N30_4Fin.ownReads _) (hG _)) (N30_5FinMix.relMixed _) ?_ ?_ <;> assumption

/-- **Node 30.5.** -/
theorem n30_5 : IGBlueprint.Lib.Stm.n30_5 := n30_5_of fun d => N30_4Fin.ownGraph d

end IGBlueprint.Lib.N30_5Fin
