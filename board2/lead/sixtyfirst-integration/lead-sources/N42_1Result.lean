import IGBlueprint.Outward
import Mathlib.Data.Finset.Card

/-! The first completed index agrees with any later completed stage.
A finite rank for a geometric progress argument counts the remaining
instructions together with the unvisited original boundary vertices. -/

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Classical

namespace IGBlueprint.Lib.N42_1Result

/-- The literal program step is fixed after the recorded end. -/
theorem step_of_ended {k : ℝ} {u : BoundaryPlan} {c : Outward} (h : c.ended u) :
    c.step k u = c := by simp [Outward.step,h]

/-- A sufficiently late deterministic stage equals the frozen result,
provided it has ended. -/
theorem result_eq_atStage {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField} {n : ℕ}
    (hn : (Outward.atStage k b u h n).ended u) :
    Outward.result k b u h = Outward.atStage k b u h n := by
  let S : Set ℕ := {m | (Outward.atStage k b u h m).ended u}
  let m := Outward.count k b u h
  have hm : m∈S := Nat.sInf_mem ⟨n,hn⟩
  have hmn : m≤n := Nat.sInf_le (s:=S) hn
  have hfixed : (Outward.step k u) (Outward.atStage k b u h m) =
      Outward.atStage k b u h m := step_of_ended hm
  unfold Outward.result
  change Outward.atStage k b u h m = Outward.atStage k b u h n
  conv_rhs => rw [←Nat.sub_add_cancel hmn]
  unfold Outward.atStage
  rw [Function.iterate_add_apply]
  exact (Function.iterate_fixed hfixed (n-m)).symm

/-- Unvisited original vertices are read from the accumulated trace. -/
def unvisited (b : Steps) (c : Outward) : Finset ℝ :=
  b.changes.filter fun x => realPt x ∉ c.state.past.trace

/-- The rank counts only original vertices and the remaining instructions. -/
def rank (b : Steps) (u : BoundaryPlan) (c : Outward) : ℕ :=
  u.length-c.index+(unvisited b c).card

theorem unvisited_subset {b : Steps} {c d : Outward}
    (hcd : c.state.past.trace ⊆ d.state.past.trace) :
    unvisited b d ⊆ unvisited b c := by
  intro x hx
  have he := Finset.mem_filter.1 hx
  exact Finset.mem_filter.2 ⟨he.1,fun h => he.2 (hcd h)⟩

theorem rank_le {b : Steps} {u : BoundaryPlan} {c d : Outward}
    (hi : c.index≤d.index) (hcd : c.state.past.trace ⊆ d.state.past.trace) :
    rank b u d ≤ rank b u c :=
  Nat.add_le_add (Nat.sub_le_sub_left hi _) (Finset.card_le_card (unvisited_subset hcd))

/-- Using an instruction reduces the rank before the end of the program. -/
theorem rank_lt_of_index {b : Steps} {u : BoundaryPlan} {c d : Outward}
    (hc : c.index<u.length) (hi : c.index<d.index)
    (hcd : c.state.past.trace ⊆ d.state.past.trace) : rank b u d < rank b u c := by
  have hcard := Finset.card_le_card (unvisited_subset (b:=b) hcd)
  unfold rank
  omega

/-- An automatic boundary advance to an untouched original vertex
strictly reduces the rank, even if the current instruction is retained. -/
theorem rank_lt_of_vertex {b : Steps} {u : BoundaryPlan} {c d : Outward}
    (hi : c.index≤d.index) (hcd : c.state.past.trace ⊆ d.state.past.trace)
    {x : ℝ} (hx : x∈b.changes) (hc : realPt x∉c.state.past.trace)
    (hd : realPt x∈d.state.past.trace) : rank b u d < rank b u c := by
  have hsub := unvisited_subset (b:=b) hcd
  have hxc : x∈unvisited b c := Finset.mem_filter.2 ⟨hx,hc⟩
  have hxd : x∉unvisited b d := fun hx => (Finset.mem_filter.1 hx).2 hd
  have hstrict : unvisited b d ⊂ unvisited b c :=
    Finset.ssubset_iff_subset_ne.2 ⟨hsub,fun he => hxd (he.symm ▸ hxc)⟩
  exact Nat.add_lt_add_of_le_of_lt (Nat.sub_le_sub_left hi _) (Finset.card_lt_card hstrict)

theorem rank_bound (b : Steps) (u : BoundaryPlan) (c : Outward) :
    rank b u c ≤ u.length+b.changes.card := by
  exact Nat.add_le_add (Nat.sub_le _ _) (Finset.card_le_card (Finset.filter_subset _ _))

end IGBlueprint.Lib.N42_1Result

#print axioms IGBlueprint.Lib.N42_1Result.result_eq_atStage
#print axioms IGBlueprint.Lib.N42_1Result.rank_le
#print axioms IGBlueprint.Lib.N42_1Result.rank_lt_of_index
#print axioms IGBlueprint.Lib.N42_1Result.rank_lt_of_vertex
#print axioms IGBlueprint.Lib.N42_1Result.rank_bound
