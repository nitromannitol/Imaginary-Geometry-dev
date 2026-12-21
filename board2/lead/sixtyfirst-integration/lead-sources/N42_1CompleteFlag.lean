import IGBlueprint.Outward

/-! The final through instruction cannot be used at a finite threshold.
Hence the end of a complete program always has the actual done flag,
independently of all stochastic or boundary regularity arguments. -/

set_option autoImplicit false
noncomputable section

open Set
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N42_1CompleteFlag

private theorem live_push_index {u : BoundaryPlan} {c : Outward} (hc : c.index<u.length)
    (d : SwitchState) (i : BoundaryTurn) (a : Option Stage) (s : Option Side) (τ L : ℝ≥0∞)
    (hLast : c.index+1=u.length → τ=⊤)
    (hd : (c.push d i a s τ L).state.done=false) : (c.push d i a s τ L).index<u.length := by
  change decide (min τ L=⊤)=false at hd
  change (if τ≤L then c.index+1 else c.index)<u.length
  by_cases ht : τ≤L
  · rw [if_pos ht]
    by_contra! hn
    have he : c.index+1=u.length := by omega
    have hτ := hLast he
    have hL : L=⊤ := top_le_iff.mp (hτ ▸ ht)
    simp [hτ,hL] at hd
  · rwa [if_neg ht]

/-- A complete instruction list has positive length. -/
theorem complete_nonempty {u : BoundaryPlan} (hu : u.complete) : 0<u.length := by
  obtain ⟨i,hi,hthrough⟩ := hu
  obtain ⟨v,rfl⟩ := List.getLast?_eq_some_iff.1 hi
  simp

/-- At the last index the chosen instruction is the literal through one. -/
theorem through_of_last {u : BoundaryPlan} (hu : u.complete) {n : ℕ} (hn : n+1=u.length)
    {i : BoundaryTurn} (hi : u[n]?=some i) : i.through := by
  obtain ⟨j,hj,ht⟩ := hu
  rw [List.getLast?_eq_getElem?,show u.length-1=n by omega,hi] at hj
  have he : i=j := Option.some.inj hj
  exact he.symm ▸ ht

/-- For a complete program, an unfinished new state still indexes a
remaining instruction. This uses the same literal push and test rules. -/
theorem live_step_index {k : ℝ} {u : BoundaryPlan} (hu : u.complete) {c : Outward}
    (hc : c.state.done=false → c.index<u.length)
    (hd : (Outward.step k u c).state.done=false) : (Outward.step k u c).index<u.length := by
  by_cases he : c.ended u
  · rw [Outward.step,if_pos he] at hd ⊢
    exact hc hd
  have hci : c.index<u.length := lt_of_not_ge (fun h=>he (Or.inr h))
  have hget : ∃ i, u[c.index]?=some i := ⟨u[c.index],List.getElem?_eq_getElem hci⟩
  obtain ⟨i,hi⟩ := hget
  have ht : c.index+1=u.length → i.through := fun h=>through_of_last hu h hi
  rw [Outward.step,if_neg he,hi] at hd ⊢
  change (if c.state.runs k i.θ then c.flow k i else c.goAlong k i).state.done = false at hd
  change (if c.state.runs k i.θ then c.flow k i else c.goAlong k i).index < u.length
  by_cases hr : c.state.runs k i.θ
  · rw [if_pos hr] at hd ⊢
    unfold Outward.flow at hd ⊢
    exact live_push_index hci _ i _ _ _ _ (fun h=>(ht h).1 _ _) hd
  · rw [if_neg hr] at hd ⊢
    unfold Outward.goAlong at hd ⊢
    exact live_push_index hci _ i _ _ _ _ (fun h=>(ht h).2 _ _) hd

/-- Every unfinished stage still has an instruction to execute. -/
theorem live_atStage {k : ℝ} {b : Steps} {u : BoundaryPlan} (hu : u.complete) (h : HField) (n : ℕ) :
    (Outward.atStage k b u h n).state.done=false → (Outward.atStage k b u h n).index<u.length := by
  induction n with
  | zero => exact fun _=>complete_nonempty hu
  | succ n ih =>
    rw [Outward.atStage,Function.iterate_succ_apply']
    exact live_step_index hu ih

/-- In particular, a completed through program cannot terminate merely
by exhausting the instruction list while it is still live. -/
theorem done_of_ended {k : ℝ} {b : Steps} {u : BoundaryPlan} (hu : u.complete) (h : HField) (n : ℕ)
    (he : (Outward.atStage k b u h n).ended u) : (Outward.atStage k b u h n).state.done=true := by
  rcases he with he|he
  · exact he
  · by_contra hn
    have hf : (Outward.atStage k b u h n).state.done=false := by
      cases hdone : (Outward.atStage k b u h n).state.done <;> simp_all
    exact (not_le_of_gt (live_atStage hu h n hf)) he

end IGBlueprint.Lib.N42_1CompleteFlag

#print axioms IGBlueprint.Lib.N42_1CompleteFlag.done_of_ended
