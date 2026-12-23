import IGBlueprint.Lib.N65_3FinBiJ
import IGBlueprint.Lib.N65_3FinRpg
import IGBlueprint.Lib.N65_3FinTct
import IGBlueprint.Lib.N65_3FinUrn
import IGBlueprint.Lib.N65_3FinAsm
import IGBlueprint.Lib.N65_3FinGar

/-!
# Node 65.3: the end, from the last step `WallStep`

`keepJoint_of_wall`: common arcs go on at the joint, from `WallStep`, with `cutStep`, `match_late`, `sideStep_of` and `portStep`. `statement_of_wall`: 65.3 from `WallStep` and its
inputs 35.3, 47.2, the first clause of 50.2 and 63.7.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N65_4Fin (Split HasStage)
open IGBlueprint.Fusion (parentArm)

/-- **Common arcs go on at the joint**, from the last step. -/
theorem keepJoint_of_wall (hi : N66_3Fin.Inp) (h4 : WallStep) : KeepJoint := by
  intro K w u hK hw hu z hz
  obtain ⟨E, hE, hEf, hEr, hH⟩ := N65_4Fin.hold_good (N47_2Fin.dual_flowing hK.1)
  filter_upwards [cutStep hi K w u hK hw hu (fun v h => Lvl (fusedAt K .bare h v) ∧ ∀ (s σ : Side) (x y : ℝ), Behind (fusedAt K .bare h v) s x σ →
      (parentArm (fusedAt K .bare h v) s).run x = realPt y → HasStage E (dual K) s σ (centeredOut (dual K) h) (parentArm (fusedAt K .bare h v) s) x y)
      fun v hv => (lvl_ae hi hK (N36_2Fin.bare_branching hK.1) hv).and (sideStep_of hi K hK E hE hEf v hv),
    lvl_ae hi hK hw hu, h4 K w u hK hw hu, holds_ae u hK hz hH, N65_4Fin.rayStep K w hK hw z hz] with g a1 a2 ⟨t₄, b4, a4⟩ a5 a6
  intro d p q χ κ ψ hS hin
  obtain ⟨m, hm, -, eT, -⟩ := a2.birth
  obtain ⟨t, ht, v, h, c, O, ⟨hF, hside⟩, hC⟩ := a1 (max m t₄) (max_lt hm b4)
  obtain ⟨x, y, hT, hB⟩ := match_late a2 hF ((le_max_left _ _).trans ht.le) eT hC hS
  obtain ⟨i, hi', hW⟩ := a4 t ((le_max_right _ _).trans_lt ht) _ c O hC hF.two.base p q χ κ ψ hS x y hT hin
  obtain ⟨p', q', χ', κ', ψ', hS', hx⟩ := hB.1
  exact portStep d _ t c O E z p x y i hu hK hC (fun e he => hEr e he) a5 (fun j => (a6.good j _).1.1) ⟨hS'.mem.1.trans hx.1, hx.2⟩ hT (hside _ _ x y hB hT.real) hi' hW hin

/-- **The crossing at the new birth lift**, from the last step. -/
theorem crossLeft_of_wall (hi : N66_3Fin.Inp) (h4 : WallStep) : CrossStep .left := runStep_of hi (keepJoint_of_wall hi h4)

/-- **65.3**, from the last step and its inputs. -/
theorem statement_of_wall (h4 : WallStep) (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) : Statement :=
  statement_of_crossings (arriveStep h35 h47 h50 h63) (crossLeft_of_wall ⟨h35, h47, h50, h63⟩ h4) h35 h47 h50 h63

end IGBlueprint.Lib.N65_3Fin
