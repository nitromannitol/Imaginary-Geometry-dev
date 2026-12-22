import IGBlueprint.Lib.N59_2ParametricArc
import IGBlueprint.Lib.N59_2SimpleJoin
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N27_1_ReachStep
import IGBlueprint.Lib.N27_1_BallReach

/-! 27.1: reach spreads over a connected set. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N59_2

theorem ReachSpread {S D : Set ℂ} (hs : IsConnected S)
    (ho : ∀ z ∈ S, D ∈ 𝓝 z) {x : ℂ} (hx : x ∉ S)
    (hm : ∃ u ∈ S, simpleReach D x u) :
    ∀ v ∈ S, simpleReach D x v := by

  have key : ∀ z ∈ S, ∃ r > 0, ∀ w ∈ ball z r, (simpleReach D x w ↔ simpleReach D x z) := by
    intro z hz
    have hxz : x ≠ z := fun h => hx (h ▸ hz)
    obtain ⟨r1, hr1, h1⟩ := Metric.mem_nhds_iff.1 (ho z hz)
    refine ⟨min r1 (dist x z), lt_min hr1 (dist_pos.2 hxz), fun w hw => ?_⟩
    by_cases hwz : w = z
    · rw [hwz]
    have hsub : ball z (min r1 (dist x z)) ⊆ D := (ball_subset_ball (min_le_left _ _)).trans h1
    have hxw : x ≠ w := by
      rintro rfl
      exact absurd (mem_ball.1 hw) (not_lt.2 (min_le_right _ _))
    obtain ⟨h2, h3⟩ := BallReach hw hwz hsub
    exact ⟨fun h => ReachStep h h2 hxz, fun h => ReachStep h h3 hxw⟩
  choose r hr hiff using key
  let A : Set ℂ := ⋃ z, ⋃ hz : z ∈ S, ⋃ _ : simpleReach D x z, ball z (r z hz)
  let B : Set ℂ := ⋃ z, ⋃ hz : z ∈ S, ⋃ _ : ¬ simpleReach D x z, ball z (r z hz)
  intro v hv
  by_contra hnv
  obtain ⟨u, hu, hru⟩ := hm
  have hA : IsOpen A := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hB : IsOpen B := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hcov : S ⊆ A ∪ B := by
    intro w hw
    by_cases h : simpleReach D x w
    · exact Or.inl (mem_iUnion.2 ⟨w, mem_iUnion.2 ⟨hw, mem_iUnion.2 ⟨h, mem_ball_self (hr w hw)⟩⟩⟩)
    · exact Or.inr (mem_iUnion.2 ⟨w, mem_iUnion.2 ⟨hw, mem_iUnion.2 ⟨h, mem_ball_self (hr w hw)⟩⟩⟩)
  have huA : u ∈ A := mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨hu, mem_iUnion.2 ⟨hru, mem_ball_self (hr u hu)⟩⟩⟩
  have hvB : v ∈ B := mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨hv, mem_iUnion.2 ⟨hnv, mem_ball_self (hr v hv)⟩⟩⟩
  obtain ⟨w, -, hwA, hwB⟩ := hs.isPreconnected A B hA hB hcov ⟨u, hu, huA⟩ ⟨v, hv, hvB⟩
  simp only [A, B, mem_iUnion] at hwA hwB
  obtain ⟨z1, hz1, h1, hw1⟩ := hwA
  obtain ⟨z2, hz2, h2, hw2⟩ := hwB
  exact h2 ((hiff z2 hz2 w hw2).1 ((hiff z1 hz1 w hw1).2 h1))

end IGBlueprint.Lib.N27_1
