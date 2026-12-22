import IGBlueprint.Lib.N30_1FinRuleRun
import IGBlueprint.Lib.N30_1FinRuleTurn

/-!
# Node 30.1: two rays without common arcs (`GoalNR`)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

theorem goalNR : GoalNR := by
  intro x y z w hx hy hco hrev hX
  refine ⟨fun J _ => ?_, fun a b c d hab hcd hsub hi => ?_, goalTurn x y hy.arc hX⟩
  · rw [show {s | ∃ t ∈ J, Germ x y s t} = ∅ from
      eq_empty_of_forall_notMem fun s ⟨t, _, h⟩ => hco s t h.co]
    exact ordConnected_empty
  · obtain ⟨s, -, t, -, h | h⟩ := goalRun x y hx.cont hy.cont hx.arc a b c d hab hcd hsub hi
    · exact absurd h.co (hco s t)
    · exact absurd h.co (hrev s t)

end IGBlueprint.Lib.N30_1Fin
