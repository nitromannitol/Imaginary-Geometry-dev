import IGBlueprint.Lib.N27_1HalfData
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6

variable {i : ℕ} {s : ℚ} {k d y : ℝ} {e : Side} {r : Rec}
    {f : ℂ → ℂ} {a m : ℂ → ℝ} {I : Set ℝ} {obs : Window}

/-- IG 27.1 piece 3.05: shrink the receiving interval and the launch half-disk together. -/
theorem commonRadii (hy : y ≠ 0) (hw : oneObs y f a I obs)
    (ho : ∃ ρ : ℝ, 0 < ρ ∧ ball (0 : ℂ) ρ ∩ IGBlueprint.H ⊆ points obs)
    (hu : ∀ᶠ x' in 𝓝 y, ∃ x ∈ Ioo (-min d 2) (min d 2), receives e f a x' x) :
    ∃ b : ℝ, 0 < b ∧ b ≤ |y|/2 ∧
    let J := Ioo (y-b) (y+b)
    y ∈ J ∧ J ⊆ interior (Corridor.mk hWin obs 0 y f a).contacts ∧
      (∀ x' ∈ J, ∃ x ∈ Ioo (-min d 2) (min d 2), receives e f a x' x) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ball (0 : ℂ) ρ ∩ IGBlueprint.H ⊆ points obs ∧
        Disjoint (Ioo (-ρ) ρ) J := by
  obtain ⟨-, -, -, -, hyc, -⟩ := hw
  obtain ⟨ρ, hρ, hρs⟩ := ho
  have h1 : ∀ᶠ x' in 𝓝 y, x' ∈ interior (Corridor.mk hWin obs 0 y f a).contacts :=
    isOpen_interior.mem_nhds hyc
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hu)
  have hy2 : 0 < |y|/2 := half_pos (abs_pos.2 hy)
  refine ⟨min (δ/2) (|y|/2), lt_min (half_pos hδ) hy2, min_le_right _ _, ?_⟩
  intro J
  have hb0 : 0 < min (δ/2) (|y|/2) := lt_min (half_pos hδ) hy2
  have hmem : ∀ x' ∈ J, x' ∈ ball y δ := by
    intro x' hx'
    rw [mem_ball, Real.dist_eq, abs_lt]
    have := min_le_left (δ/2) (|y|/2)
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  refine ⟨⟨by linarith, by linarith⟩, fun x' hx' => (hb x' (hmem x' hx')).1,
    fun x' hx' => (hb x' (hmem x' hx')).2, min ρ (|y|/2), lt_min hρ hy2, ?_, ?_⟩
  · exact (inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))).trans hρs
  · rw [Set.disjoint_left]
    intro t ht htJ
    have h2 : |t| < |y|/2 := (abs_lt.2 ⟨ht.1, ht.2⟩).trans_le (min_le_right _ _)
    have h3 : |t - y| < |y|/2 := by
      have := min_le_right (δ/2) (|y|/2)
      exact abs_lt.2 ⟨by linarith [htJ.1], by linarith [htJ.2]⟩
    have h4 := abs_sub_abs_le_abs_sub y t
    rw [abs_sub_comm] at h4
    linarith

end IGBlueprint.Lib.N27_1.Q025
