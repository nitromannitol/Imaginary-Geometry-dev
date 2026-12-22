import IGBlueprint.Lib.N27_1Hyp
import IGBlueprint.Lib.N5_4

/-! Node 27.1 (board draft, igc-c2): elementary reductions of `WallTrial`.
The event in `WallTrial k e J` is monotone in `J`. Every open `J ∋ 0` contains some
`Ioo (-δ) δ` with `0 < δ ≤ 2`, so the first conjunct of 27.1 reduces to symmetric
intervals with radius at most 2, which makes `|x| < 2` automatic. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem wallTrial_mono {k : ℝ} {e : Side} {J J' : Set ℝ} (hJ : J ⊆ J')
    (h : WallTrial k e J) : WallTrial k e J' := by
  unfold WallTrial at h ⊢
  refine N5_4.positive_mono (fun y hy => ?_) h
  obtain ⟨h1, h2, x, hx, h3⟩ := hy
  exact ⟨h1, h2, x, hJ hx, h3⟩

theorem exists_Ioo_subset {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 2 ∧ Ioo (-δ) δ ⊆ J := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ 0 h0
  refine ⟨min ε 2, lt_min hε two_pos, min_le_right _ _, fun x hx => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩

/-- First conjunct of 27.1 from the small symmetric case. -/
theorem wallTrial_of_small {k : ℝ}
    (h : ∀ (e : Side) (δ : ℝ), 0 < δ → δ ≤ 2 → WallTrial k e (Ioo (-δ) δ)) :
    ∀ (e : Side) (J : Set ℝ), IsOpen J → 0 ∈ J → WallTrial k e J := by
  intro e J hJ h0
  obtain ⟨δ, hδ, hδ2, hsub⟩ := exists_Ioo_subset hJ h0
  exact wallTrial_mono hsub (h e δ hδ hδ2)

end IGBlueprint.Lib.N27_1
