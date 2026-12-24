import IGBlueprint.Lib.N40_4FinInd
import IGBlueprint.Lib.N40_4FinTop

/-!
# Node 40.4: the switched graph in each occupied component

`followStep`: in a fibre of the entry history the own state follows the ray through the gap. `n40_4_rep`: node 40.4 in the wording
of the shared repository.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib

/-- **The switched path in a gap.** -/
theorem followStep : FollowStep := by
  intro K p u hp hu
  obtain ⟨J, hJ, h1⟩ := lb_ae hp hu
  refine ⟨J, hJ, ?_⟩
  filter_upwards [h1] with d a1 l hl
  obtain ⟨κ, hκ, a2⟩ := a1 l hl
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [a2] with b ⟨n, D, b', L⟩
  have := L.prob
  obtain ⟨T, hT, b2⟩ := L.fb.tests
  refine ⟨T, hT, ?_⟩
  filter_upwards [lb_held L hT, b2] with h c1 c2
  have key : ∀ i ≤ (marks u p l h).length, Arv u p l T i h := by
    intro i
    induction i with
    | zero => exact fun _ => arv_zero
    | succ i ih =>
      intro hi
      have A := ih (by omega)
      have h3 := c1 i A
      have h4 := (c2 i (by omega) (A.rc i le_rfl) h3).1 (by omega)
      refine ⟨hi, fun j hj => ?_, fun j hj => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with h5 | rfl
        · exact A.rc j (by omega)
        · exact h4
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h5 | rfl
        · exact A.hd j h5
        · exact h3
  refine ⟨fun i => ?_, (c2 _ le_rfl ((key _ le_rfl).rc _ le_rfl) (c1 _ (key _ le_rfl))).2 rfl⟩
  have hi : i.val < (marks u p l h).length := i.isLt
  have h4 := ((key (i.val+1) (by omega)).rc _ le_rfl).resolve_left (by omega)
  refine ⟨h4.1, h4.2.trans ?_⟩
  have e : (marks u p l h).getD (i.val+1-1) (pt 0) = (marks u p l h).get ⟨i.val, hi⟩ := by
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi]; rfl
  rw [e]; rfl

/-- **Node 40.4.** -/
theorem n40_4_rep : Stm40_4 := n40_4_of_follow followStep

end IGBlueprint.Lib.N40_4Fin
