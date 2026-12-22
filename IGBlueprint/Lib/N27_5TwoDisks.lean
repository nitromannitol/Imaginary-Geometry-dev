import IGBlueprint.CompactExits
import IGBlueprint.Lib.N27_5Defs

/-! Countably many pairs of nested disks cover a window (Node 27.5). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_5

theorem twoDisks (O : Window) :
    ∃ L : Set (Window × Window), L.Countable ∧
      (∀ p ∈ L, Disk p.1 ∧ Disk p.2 ∧ insideCompactly p.1 p.2 ∧
        insideCompactly p.2 O ∧ insideCompactly p.1 O) ∧
      ∀ w ∈ points O, ∃ p ∈ L, w ∈ points p.1 := by
  set c : ℕ × ℕ → ℂ := fun d => TopologicalSpace.denseSeq ℂ d.1 with hc
  set r : ℕ × ℕ → ℝ := fun d => 1 / ((d.2 : ℝ) + 1) with hr
  have hr0 : ∀ d, 0 < r d := fun d => by
    simp only [hr]
    positivity
  set disk : ℂ → ℝ → Window := fun z ρ => ⟨ball z ρ, isOpen_ball⟩ with hdisk
  refine ⟨(fun d => (disk (c d) (r d), disk (c d) (2 * r d))) ''
      {d | closedBall (c d) (2 * r d) ⊆ points O}, (to_countable _).image _, ?_, ?_⟩
  · rintro p ⟨d, hd, rfl⟩
    have h0 := hr0 d
    have hcl : ∀ ρ : ℝ, closure (points (disk (c d) ρ)) ⊆ closedBall (c d) ρ :=
      fun ρ => closure_ball_subset_closedBall
    have hcp : ∀ ρ : ℝ, IsCompact (closure (points (disk (c d) ρ))) := fun ρ =>
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hcl ρ)
    refine ⟨⟨c d, r d, h0, rfl⟩, ⟨c d, 2 * r d, by positivity, rfl⟩,
      ⟨hcp _, (hcl _).trans (closedBall_subset_ball (by linarith))⟩,
      ⟨hcp _, (hcl _).trans hd⟩,
      ⟨hcp _, (hcl _).trans ((closedBall_subset_closedBall (by linarith)).trans hd)⟩⟩
  · intro w hw
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 O.isOpen w hw
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 5 by positivity)
    obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt w
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    have hmem : closedBall (c (m, n)) (2 * r (m, n)) ⊆ points O := by
      refine (closedBall_subset_ball' ?_).trans hεO
      change 2 * (1 / ((n : ℝ) + 1)) + dist (TopologicalSpace.denseSeq ℂ m) w < ε
      rw [dist_comm]
      linarith
    exact ⟨_, ⟨(m, n), hmem, rfl⟩, hm⟩

end IGBlueprint.Lib.N27_5
