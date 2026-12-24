import IGBlueprint.Lib.N69_3FinJdi
import IGBlueprint.Lib.N69_3FinHol

/-!
# Node 69.3, `JunctStep`: the last step of a run and the first one

**`last_step`**: the last step of a finished run is a strand which lives for ever, or a walk to the pole along a side whose total is at most `-2`.
**`first_step`**: the run begins with a piece of the strand, or with a piece of the walk, of the first turn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField}

/-- Without a site off the root the total is the weight at the root. -/
theorem free_total {w : Word} (ho : w.ordered) {s : Side} (hs : ∀ x ∈ w.sites s, x ∉ s.ray) : w.total s = w.cum s 0 := by
  rw [N14_1.cum_list', N8_3Fin.total_eq_sum]
  congr 1
  refine List.map_congr_left fun m hm => (ite_eq_left ?_).symm
  have h2 := hs m.1 ⟨m.2, hm⟩
  cases s
  · have h1 := N14_1.left_nonpos ho (m := m) hm
    have h3 : ¬ 0 < (-1 : ℝ) * m.1 := h2
    exact (abs_nonpos_iff.2 (le_antisymm h1 (by linarith)))
  · have h1 := N14_1.right_nonneg ho (m := m) hm
    have h3 : ¬ 0 < (1 : ℝ) * m.1 := h2
    exact (abs_nonpos_iff.2 (le_antisymm (by linarith) h1))

/-- The last step of a finished run. -/
structure Last (k : ℝ) (b : Steps) (u : BoundaryPlan) (h : HField) (m : ℕ) (x : Outward) (i : BoundaryTurn) (S : Curve) : Prop where
  stage : x = Outward.atStage k b u h m
  live : x.state.done = false
  turn : u[x.index]? = some i
  last : (Outward.result k b u h).state.last = i.θ
  past : (Outward.result k b u h).state.past = x.state.past.join (S.map x.state.chart)

theorem last_step (hk : flowing k) (hu : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π) (hP : Path k b u h) (hd : (Outward.result k b u h).state.done = true) :
    ∃ m x i S, Last k b u h m x i S ∧
      (((x.state.turn k i.θ).ready ∧ (x.state.strand k i.θ).life = ⊤ ∧ S = (x.state.strand k i.θ).path) ∨
        (¬ (x.state.turn k i.θ).ready ∧ S = alongRay (wside x k i) ∧ (x.state.turn k i.θ).total (wside x k i) ≤ -2)) := by
  rw [result_eq hk hu hP] at hd
  have hex : ∃ n, (Outward.atStage k b u h n).state.done = true := ⟨_, hd⟩
  obtain ⟨n, h1, h2⟩ : ∃ n, (Outward.atStage k b u h n).state.done = false ∧ (Outward.atStage k b u h (n+1)).state.done = true := by
    have h1 := Nat.find_spec hex
    have h2 := fun m => Nat.find_min hex (m := m)
    cases e : Nat.find hex with
    | zero => rw [e] at h1; exact Bool.noConfusion h1
    | succ n =>
      rw [e] at h1
      exact ⟨n, by simpa using h2 n (by omega), h1⟩
  set x := Outward.atStage k b u h n with hx
  have hend : (Outward.atStage k b u h (n+1)).ended u := Or.inl h2
  have hres : Outward.result k b u h = Outward.atStage k b u h (n+1) := by
    rw [result_eq hk hu hP]
    rcases le_total (n+1) (bound b u) with h | h
    · exact atStage_ended h hend
    · exact (atStage_ended h (Or.inl hd)).symm
  rw [atStage_succ, ← hx] at hres h2
  have he : ¬ x.ended u := fun he => by rw [step_ended he, h1] at h2; exact Bool.noConfusion h2
  obtain ⟨-, i, hi, hidx⟩ := exists_turn he
  have hfit := ((hP.st n).live h1).1
  refine ⟨n, x, i, ?_⟩
  by_cases hr : x.state.runs k i.θ
  · rw [step_flow he hidx hr] at h2 hres
    rcases lt_or_eq_of_le (le_top : ftime x k i ≤ ⊤) with ht | ht
    · rw [flow_fin ht] at h2; exact Bool.noConfusion h2
    · rw [flow_top ht] at hres
      exact ⟨_, ⟨rfl, h1, hidx, by rw [hres], by rw [hres]⟩, Or.inl ⟨hr.2, top_le_iff.1 (ht ▸ min_le_right _ _), rfl⟩⟩
  · rw [step_walk he hidx hr] at h2 hres
    have hn : ¬ (x.state.turn k i.θ).ready := fun h => hr ⟨h1, h⟩
    rcases lt_or_eq_of_le (le_top : wtime x k i ≤ ⊤) with ht | ht
    · rw [walk_fin ht] at h2; exact Bool.noConfusion h2
    · rw [walk_top ht] at hres
      refine ⟨_, ⟨rfl, h1, hidx, by rw [hres], by rw [hres]⟩, Or.inr ⟨hn, rfl, ?_⟩⟩
      have ho : (x.state.turn k i.θ).ordered := turnW_ordered hfit.ord _
      rw [free_total ho fun z hz hz' => absurd (ht ▸ wtime_le hz hz') (not_le.2 ENNReal.ofReal_lt_top)]
      exact wside_dead ho hn

end IGBlueprint.Lib.N69_3Fin
