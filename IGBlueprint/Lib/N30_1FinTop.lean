import IGBlueprint.Lib.Stm30_1
import IGBlueprint.Lib.N30_1FinAsm
import IGBlueprint.Lib.N30_1FinFamily
import IGBlueprint.Lib.N27_5Closed

/-!
# Node 30.1 from the frozen 28.2 and the goals

`n30_1_from`: the exact statement of 30.1 from the exact statement of 28.2, the rules for pairs of paths
(`Rules`), `GoalContact` and the circular charts of the faces (`GoalFaces`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N30_1Fin

open IGBlueprint

theorem n30_1_from (R : Rules) (hc : GoalContact) (h7 : N30_1FinKoebe.GoalFaces)
    (h28 : type_of% @IGBlueprint.n28_2) : IGBlueprint.Lib.Stm.n30_1 := by
  intro n Ω _ d P h γ hf
  have hz : ∀ i, d.z i ∈ points d.b.U := fun i => (hf.2.2.2.2.2.2.1 i).1
  filter_upwards [ae_family R N27_5Closed.n27_5 h28 d hf] with x hx l s hfit hcut _ V hVc hV hK A hA
  exact finiteExceptions_of_family h7 hc hz hx s hfit hcut hVc hV hK hA

end IGBlueprint.Lib.N30_1Fin
