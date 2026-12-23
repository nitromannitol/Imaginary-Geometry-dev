import IGBlueprint.Lib.Stm62_8
import IGBlueprint.Exceptional
import IGBlueprint.S63HostData
import IGBlueprint.Lib.N50_2FinStp

/-!
# Node 63.1: the statement

The functions of a `Host` which read the plain filling, a chord with a random word or the lifted banks are repeated here, over those of
`N50_2FinDefs`, because ours read `sampleStage`, `graphPath` and `diskVersion` where theirs read `criticalStage`, `jointGraph` and
`jointDisk`. Two texts differ: `fresh` is empty when there is no switch, and the last two clauses of `restarts` are asked only when there is
a switch.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Host (inNativeD)
export IGBlueprint.Host (arm actualArm foot attachment oldSide old newSide fresh x launch active finalArc genuineSide restarts follows twoShores)
export IGBlueprint (jointGraph)
export IGBlueprint.Lib.N56_9Fin (fullLift geometricBanks)
export IGBlueprint.Host (inD)
export IGBlueprint.Lib.N50_2Fin (word field)
export IGBlueprint.Host (depth closing resolved outD common)
export IGBlueprint.Lib.N34_5Fin (Open34_4)

section Rep

/-- **63.1**. -/
def Statement : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ) (B : Ω → PlaneList) (_hK : narrow K) (_hB : PlaneList.law (dual K) P B),
    (∃ i j, 0 < P {x | (Host.mk K (B x) i j).clean}) ∧
    ∀ᵐ x ∂P, ∀ i j, let d := Host.mk K (B x) i j;
                      d.clean → resolved d ∧ ∀ s, twoShores d s

/-- 62.8. -/
def Open62_8 : Prop := IGBlueprint.Lib.Stm.n62_8

/-- 50.2. -/
abbrev Open50_2 : Prop := N50_2Fin.Statement

end Rep

end IGBlueprint.Lib.N63_1Fin
