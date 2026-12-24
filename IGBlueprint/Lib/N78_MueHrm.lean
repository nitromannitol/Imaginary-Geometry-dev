import IGBlueprint.Lib.N78_MueTxt
import IGBlueprint.Lib.N78_MubTop
import IGBlueprint.Lib.N78_MuaTrn

/-!
# Node 78.1, `pair_agree_boundary`: `HarmStep` from one value at each point

`HarmStep` follows from the uniqueness of the turn and of the reading in the last chamber and `CleanStep`. When the words of `Pocket` have the new
added clause, `CleanStep` holds by definition.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd

/-- One value at each point, for the pairs without a segment of the bank. -/
def UniqStep : Prop := Each fun p I X j _ => ValueUnique p I (pr X j) (!j)

/-- The bank side of a pocket is off the held second line and its shift. -/
def CleanStep : Prop := ∀ I : AnnularCut, I.marked → ∀ X : DirectedPair, I.ordered X → Bare X → N78_Mua.CleanBank I X.2

theorem held_pr {I : AnnularCut} {X : DirectedPair} (o : I.ordered X) (j : Bool) : HeldPath I (pr X j) (!j) := by
  cases j
  · exact ⟨X.2, o⟩
  · exact ⟨X.1, o⟩

theorem uniqStep_of (hT : N78_Mua.TurnStep) (hL : N78_Mua.LastStep) (hC : CleanStep) : UniqStep := fun p hp I hI X o hb j =>
  N78_Mua.valueUnique_of hT hL hp hI (held_pr o j) fun h => by
    cases j
    · exact absurd h (by simp)
    · exact hC I hI X o hb

/-- **`HarmStep`** from one value at each point. -/
theorem harmStep_of (hU : UniqStep) : HarmStep := fun p hp I hI X o hb j => by
  have h := hU p hp I hI X o hb j
  cases j
  · exact N78_Mub.pair_harm_of (A := X.1) (B := X.2) (second := true) hI o h
  · have k := N78_Mub.pair_harm_of (A := X.2) (B := X.1) (second := false) hI o h
    rw [union_comm] at k
    exact k

end IGBlueprint.Lib.N78_Mue
