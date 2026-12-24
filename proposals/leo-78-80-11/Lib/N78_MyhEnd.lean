import IGBlueprint.Lib.N78_Myh
import IGBlueprint.Lib.N78_MyfNew

/-!
# Node 78.1, `MoveSideStep` with the corrected turn: the end

In the present words of `HeldTurn` some chamber has no turn (TEXT CHANGE), so `RecStep` is false. Here the held value is read with the corrected turn
`N78_Mue.HeldTurn'` (`N78_Myf.pairValue'`), all else word for word. `moveSide'`: **the sides of the moving path**, without a hypothesis.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myh

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mue IGBlueprint.Lib.N78_Mhd
open IGBlueprint.Lib.N78_Myf (heldValue' pairValue' held_form' bank_pr)

/-- **`N78_Mue.MoveSideStep` with the corrected turn.** -/
def MoveSideStep' : Prop := ∀ (p : PairParameters), p.good → ∀ I : AnnularCut, I.marked → ∀ X : DirectedPair, I.ordered X → Bare X → ∀ j : Bool,
  N78_Mue.Runs p I X j → SideRead p I X (pairValue' p I j X) (!j)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool}

/-- The held value of the corrected words. -/
theorem held' (hp : p.good) (hI : I.marked) (hA : HeldPath I A second) :
    Held p I A second (heldValue' p I A second) (HeldTurn' I (I.pieces A second).1 (I.pieces A second).2) := by
  intro D hD v hv τ hτ N hN hs hoff w₀ hw₀ h0 w hw
  have d0 : ∀ u : ℂ, deck 0 u = u := fun u => by simp [deck]
  have h1 := (held_form' (j := 0) hp hI hA (Or.inl ⟨hD, hv, hτ, rfl⟩) hN hs hoff hw₀ (by rw [d0]; exact h0) w hw).2
  rwa [d0] at h1

/-- **The sides of the moving path, with the corrected turn.** No hypothesis. -/
theorem moveSide' : MoveSideStep' := fun p hp I hI X o hb j hRun =>
  have hA := held_pr o j
  have hbA := bank_pr hb j
  move_core hp hI o hb j (held' hp hI hA) (recStep' p hp I hI (pr X j) (!j) hA hbA).1 (fun _ hD _ hτ => heldTurn'_fits hI hA hbA hD hτ) hRun

/-- For the record, in the present words of `HeldTurn`: only `RecStep` is left, which is false there. -/
theorem moveSide_rec (h1 : RecStep) : MoveSideStep := moveSide_of (N78_Myf.shared_of h1 N78_Myk.coverStep N78_Myj.flowWallStep)

end IGBlueprint.Lib.N78_Myh
