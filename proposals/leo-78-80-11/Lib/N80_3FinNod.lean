import IGBlueprint.Lib.N80_3FinNodRib
import IGBlueprint.Lib.N80_3FinFol
import IGBlueprint.Lib.N80_3FinCfd
import IGBlueprint.Lib.N80_3FinGrwTop
import IGBlueprint.Lib.N79_1PosFin

/-!
# Node 80.3 from the nodes 79.1, 80.1, 80.2 and what is open in the lines of 79.1

`Stm80_3` is the exact text of the frozen node. `n80_3_of_lines`: from the three nodes and `lines_nested`, `tip_lineBefore`, `line_reference_second`.
`n80_3_of_nodes`: the same with `tip_lineBefore` replaced by what it rests on, `disk_followed` and `follows_edge`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Nod

open IGBlueprint

/-- The exact text of 80.3. -/
def Stm80_3 : Prop := ∀ (p : PairParameters) (_hp : p.good) (M : OuterObservation) (_hM : M.good) (_hm : M.matched p),
    ∃ s₀, ∀ a b C : ℝ, s₀ ≤ a → a ≤ b → 0 ≤ C →
      ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut,
        I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b →
        |I.slope p| ≤ C → ε ≤ I.successProbability p

/-- Part 4 of step 1a of 79.1, without hypotheses. -/
theorem identStep : N79_1Pos.IdentStep :=
  N79_1Pos.ident_of N79_1Pos.tubeStep N79_1Pos.fieldStep N79_1PosSta.codeStep N79_1Pos.startStep N79_1Pos.insideStep
    (N79_1Pos.openingStep_of N79_1Pos.fieldStep N79_1Cov.coverStep N79_1PosSho.shortStep)

/-- **Node 80.3** from three texts about the lines of 79.1. -/
theorem n80_3_of_lines (h791 : Open79_1) (h801 : Open80_1) (h802 : Open80_2) (hN : N79_1CmnInn.NestedLines) (hT : Fol.TipLine)
    (hS : type_of% @QLines.line_reference_second) : Stm80_3 :=
  n80_3_of h791 h801 h802 Edg.edgeStep
    (ribbonStep1_used unitTubeStep N79_1Pos.fieldStep identStep N79_1Pos.landStep N79_1Pos.topStep (usedStep_of h791 hN hT hS))
    (Col.collarStep_of h791 Cht.chartStep Cfd.fieldStep Loc.localStep (Fol.followStep_of hT) (uniqueStep_of hN) Loc.markStep Grw.growStep)
    radialGap Clk.clockStep

/-- **Node 80.3** from 79.1, 80.1, 80.2 and the four open texts of 79.1: `lines_nested`, `line_reference_second`, `disk_followed`, `follows_edge`. -/
theorem n80_3_of_nodes (h791 : Open79_1) (h801 : Open80_1) (h802 : Open80_2) (hN : N79_1CmnInn.NestedLines)
    (hS : type_of% @QLines.line_reference_second) (hD : N79_1Fed.DiskFollowStep) (hE : type_of% @QLines.follows_edge) : Stm80_3 :=
  n80_3_of_lines h791 h801 h802 hN (tipLine_of (refFollows_of hD hE)) hS

end IGBlueprint.Lib.N80_3Fin.Nod
