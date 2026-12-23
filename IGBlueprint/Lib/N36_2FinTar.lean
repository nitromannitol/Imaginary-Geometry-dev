import IGBlueprint.Lib.N36_2FinTarMain
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N36_2FinCrv

/-!
# Node 36.2: from the marks to each target

`targetStep`: a curve whose projections to a dense set of interior targets are the branches of the field projects to the branch at each target.
35.3 gives the agreement of two branches up to the split of their targets; the rest is deterministic (`Setup.det`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib

/-- **From the marks to each target.** -/
theorem targetStep : TargetStep := by
  intro h K hK G _ hG S hSH hSc hS hp v hv
  by_cases hv0 : v = pt 0
  · filter_upwards [hG] with g hg
    have e : targetBranch K .bare v g = Curve.const (pt 0) := by unfold targetBranch; rw [ite_eq_left hv0]
    rw [e, hv0]
    have h1 : pt 0 ∈ (G g).trace := by rw [hg.1.2.2.2.1, ← hv0]; exact hv
    refine ⟨h1, ?_⟩
    rw [ite_eq_left hg.1.1.symm]
  obtain ⟨-, -, -, a4⟩ := h K .bare hK (bare_branching hK) half (pt 0) pole id N17_2Close.stripChart_id
  have hy0 : ∀ y ∈ S, pt y ≠ pt 0 := fun y hy e => by
    have h1 : (0 : ℝ) < y.im := hSH hy
    rw [OnePoint.coe_injective e] at h1; simp at h1
  have hyc : ∀ y ∈ S, pt y ∈ closure half := fun y hy => subset_closure ⟨y, hSH hy, rfl⟩
  by_cases hvS : ∃ y ∈ S, v = pt y
  · obtain ⟨y, hy, rfl⟩ := hvS
    filter_upwards [hp] with g hg using (hg y hy).1
  have hag : ∀ᵐ g ∂J K, ∀ y ∈ S, (targetBranch K .bare v g).toSplit half v (pt y) =
      (targetBranch K .bare (pt y) g).toSplit half v (pt y) := by
    refine (ae_ball_iff hSc).2 fun y hy => ?_
    filter_upwards [a4 v hv (pt y) (hyc y hy) fun e => hvS ⟨y, hy, e.symm⟩] with g hg
    have h1 : (targetBranch K .bare v g).map id = _ := N1_1.map_id _
    have h2 : (targetBranch K .bare (pt y) g).map id = _ := N1_1.map_id _
    rw [h1, h2] at hg
    exact hg
  filter_upwards [hG, hp, hag, branch_end h hK hv hv0] with g ⟨h1, h2⟩ h3 h4 h5
  have hst : (G g).run 0 = pt 0 := h1.1
  have htr := h1.2.2.2.1
  have hq : ∀ y, ∃ Q, y ∈ S → Prj (G g) (targetBranch K .bare (pt y) g) (pt y) ((G g).firstTime {pt y}) Q := fun y => by
    by_cases hy : y ∈ S
    · obtain ⟨Q, hQ⟩ := (projects_iff (by rw [htr]; exact hyc y hy) (by rw [h1.1]; exact hy0 y hy)).1 (h3 y hy).1
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨fun _ => 0, fun h => absurd h hy⟩
  choose Qy hQy using hq
  have hl : ∀ y, ∃ σ σ', y ∈ S → Link (targetBranch K .bare v g) (targetBranch K .bare (pt y) g) v (pt y) σ σ' := fun y => by
    by_cases hy : y ∈ S
    · obtain ⟨σ, σ', hσ⟩ := exists_link (h4 y hy)
      exact ⟨σ, σ', fun _ => hσ⟩
    · exact ⟨0, 0, fun h => absurd h hy⟩
  choose σ σ' hσ using hl
  have hS' : Setup (G g) (targetBranch K .bare v g) (fun y => targetBranch K .bare (pt y) g) S v Qy σ σ' := by
    refine ⟨hst, htr, h2.2.trans (closure_mono ?_), hSH, hS, hv, hv0, hQy, hσ, h5.1, h5.2⟩
    rintro t ⟨w, hw, ht⟩
    have : t ∈ (G g).times (pt w) := by rw [ht]; rfl
    exact ⟨this.1, by rw [this.2]; exact ⟨w, hw, rfl⟩⟩
  refine (projects_iff (by rw [htr]; exact hv) (by rw [h1.1]; exact hv0)).2 hS'.det

end IGBlueprint.Lib.N36_2Fin
