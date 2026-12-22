import IGBlueprint.Lib.Stm30_1
import IGBlueprint.Lib.N30_1FinTop
import IGBlueprint.Lib.N30_1FinRuleContact
import IGBlueprint.Lib.N30_1FinRuleSelf
import IGBlueprint.Lib.N30_1FinRuleSwap
import IGBlueprint.Lib.N30_1FinRuleCR
import IGBlueprint.Lib.N30_1FinRuleNR
import IGBlueprint.Lib.N30_1FinKoebeDecay

/-!
# Node 30.1 from the frozen 28.2 and the open goals of Koebe's theorem

`n30_1_of_faces`: the contact part is filled in, only the circular charts of the faces are left.
`n30_1_of_open`: the same with the pieces of Koebe's theorem which have no proof yet.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N30_1Fin

open IGBlueprint IGBlueprint.Lib.N30_1FinKoebe

theorem rules : Rules := ⟨goalSelf, goalCR, goalNR, goalSwap⟩

theorem n30_1_of_faces (h7 : GoalFaces) (h28 : type_of% @IGBlueprint.n28_2) :
    IGBlueprint.Lib.Stm.n30_1 :=
  n30_1_from rules goalContact h7 h28

theorem n30_1_of_open (hRe : GoalReflect) (hL : GoalLength) (hS : GoalSetup) (hLi : GoalLimit)
    (hB : GoalBoundary) (hC : GoalCharts)
    (hF : GoalKoebe → GoalBoundary → GoalCharts → GoalFaces)
    (h28 : type_of% @IGBlueprint.n28_2) : IGBlueprint.Lib.Stm.n30_1 :=
  n30_1_of_faces (hF (koebe_of hS (goalDecay hRe hL) hLi) hB hC) h28

end IGBlueprint.Lib.N30_1Fin
