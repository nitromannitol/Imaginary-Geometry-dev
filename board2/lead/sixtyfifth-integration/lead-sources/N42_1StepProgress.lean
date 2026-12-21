import IGBlueprint.Lib.N42_1Result

/-! The two-step rank decrease for the literal outward iteration follows
from the finite unused connector bound and the finite unused flow
threshold. An instruction used by either branch decreases immediately. -/

set_option autoImplicit false
noncomputable section

open Set
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N42_1StepProgress

open N42_1Result

theorem flow_index_le (k : ℝ) (c : Outward) (i : BoundaryTurn) :
    c.index ≤ (c.flow k i).index := by
  unfold Outward.flow Outward.push
  dsimp only
  split <;> omega

theorem walk_index_le (k : ℝ) (c : Outward) (i : BoundaryTurn) :
    c.index ≤ (c.goAlong k i).index := by
  unfold Outward.goAlong Outward.push
  dsimp only
  split <;> omega

/-- Both alternatives of the literal step either preserve or use
the current instruction. -/
theorem step_index_le (k : ℝ) (u : BoundaryPlan) (c : Outward) :
    c.index ≤ (c.step k u).index := by
  unfold Outward.step
  split
  · exact le_rfl
  · split
    · exact le_rfl
    · split
      · exact flow_index_le _ _ _
      · exact walk_index_le _ _ _

/-- The rank never increases along a step which retains the old trace. -/
theorem step_rank_le {k : ℝ} {b : Steps} {u : BoundaryPlan} {c : Outward}
    (htrace : c.state.past.trace ⊆ (c.step k u).state.past.trace) :
    rank b u (c.step k u) ≤ rank b u c :=
  rank_le (step_index_le k u c) htrace

/-- A literal unused finite active threshold is followed by a connector.
The hypotheses are the corresponding geometric facts about each branch;
all control flow and instruction accounting here use the actual program. -/
theorem progress_of_branches {k : ℝ} {b : Steps} {u : BoundaryPlan} {c : Outward}
    (hc : ¬c.ended u)
    (htrace : c.state.past.trace ⊆ (c.step k u).state.past.trace)
    (hwalk : ∀ i, u[c.index]?=some i → ¬c.state.runs k i.θ →
      ¬(c.goAlong k i).ended u → (c.goAlong k i).index=c.index →
      rank b u (c.goAlong k i)<rank b u c)
    (hflow : ∀ i, u[c.index]?=some i → c.state.runs k i.θ →
      ¬(c.flow k i).ended u → (c.flow k i).index=c.index →
      ¬(c.flow k i).state.runs k i.θ)
    (hnext : ∀ i, u[c.index]?=some i → c.state.runs k i.θ →
      ¬(c.flow k i).ended u → (c.flow k i).index=c.index →
      let d := c.flow k i
      d.state.past.trace ⊆ (d.step k u).state.past.trace ∧
      (∀ j, u[d.index]?=some j → ¬d.state.runs k j.θ →
        ¬(d.goAlong k j).ended u → (d.goAlong k j).index=d.index →
        rank b u (d.goAlong k j)<rank b u d)) :
    (c.step k u).ended u ∨ rank b u (c.step k u)<rank b u c ∨
      ((c.step k u).step k u).ended u ∨
        rank b u ((c.step k u).step k u)<rank b u c := by
  have hci : c.index<u.length := lt_of_not_ge (fun h=>hc (Or.inr h))
  have hget : u[c.index]?=some u[c.index] := List.getElem?_eq_getElem hci
  let i := u[c.index]
  by_cases hr : c.state.runs k i.θ
  · have hs : c.step k u=c.flow k i := by simp [Outward.step,hc,hget,i,hr]
    rw [hs] at htrace ⊢
    by_cases hd : (c.flow k i).ended u
    · exact Or.inl hd
    by_cases hi : c.index<(c.flow k i).index
    · exact Or.inr (Or.inl (rank_lt_of_index hci hi htrace))
    have hidx := le_antisymm (le_of_not_gt hi) (flow_index_le k c i)
    have hnr := hflow i hget hr hd hidx
    let d := c.flow k i
    have hdget : u[d.index]?=some i := by rw [show d.index=c.index from hidx];exact hget
    have hds : d.step k u=d.goAlong k i := by simp [Outward.step,hd,hdget,hnr,d]
    obtain ⟨hdt,hw⟩ := hnext i hget hr hd hidx
    have hrle : rank b u d≤rank b u c := rank_le (flow_index_le k c i) htrace
    refine Or.inr (Or.inr ?_)
    change (d.step k u).ended u ∨ rank b u (d.step k u)<rank b u c
    rw [hds] at hdt ⊢
    by_cases he : (d.goAlong k i).ended u
    · exact Or.inl he
    · apply Or.inr
      apply lt_of_lt_of_le _ hrle
      by_cases hinc : d.index<(d.goAlong k i).index
      · exact rank_lt_of_index (by rw [show d.index=c.index from hidx];exact hci) hinc hdt
      · exact hw i hdget hnr he (le_antisymm (le_of_not_gt hinc) (walk_index_le k d i))
  · have hs : c.step k u=c.goAlong k i := by simp [Outward.step,hc,hget,i,hr]
    rw [hs] at htrace ⊢
    by_cases he : (c.goAlong k i).ended u
    · exact Or.inl he
    · apply Or.inr
      apply Or.inl
      by_cases hinc : c.index<(c.goAlong k i).index
      · exact rank_lt_of_index hci hinc htrace
      · exact hwalk i hget hr he (le_antisymm (le_of_not_gt hinc) (walk_index_le k c i))

end IGBlueprint.Lib.N42_1StepProgress

#print axioms IGBlueprint.Lib.N42_1StepProgress.flow_index_le
#print axioms IGBlueprint.Lib.N42_1StepProgress.walk_index_le
#print axioms IGBlueprint.Lib.N42_1StepProgress.step_index_le
#print axioms IGBlueprint.Lib.N42_1StepProgress.step_rank_le
#print axioms IGBlueprint.Lib.N42_1StepProgress.progress_of_branches
