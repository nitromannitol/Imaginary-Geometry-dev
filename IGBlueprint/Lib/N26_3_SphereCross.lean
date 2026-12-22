import IGBlueprint.Lib.N26_3_Types

/-! 26.3: a connected set of the sphere meeting both sides of a circle meets the circle. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem sphere_cross {A : Set Sph} (hc : IsPreconnected A) {z : ℂ} {r : ℝ}
    (hin : (A ∩ (pt '' Metric.ball z r)).Nonempty)
    (hout : (A ∩ (pt '' Metric.closedBall z r)ᶜ).Nonempty) :
    ∃ w ∈ Metric.sphere z r, pt w ∈ A := by
  by_contra h
  have hO : IsOpen (pt '' Metric.ball z r) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hcont : Continuous pt := OnePoint.continuous_coe
  have hV : IsOpen (pt '' Metric.closedBall z r)ᶜ :=
    ((isCompact_closedBall z r).image hcont).isClosed.isOpen_compl
  have hsub : A ⊆ pt '' Metric.ball z r ∪ (pt '' Metric.closedBall z r)ᶜ := by
    intro p hp
    by_cases hpc : p ∈ pt '' Metric.closedBall z r
    · obtain ⟨w, hw, rfl⟩ := hpc
      rcases (Metric.mem_closedBall.1 hw).lt_or_eq with hlt | he
      · exact Or.inl ⟨w, hlt, rfl⟩
      · exact absurd ⟨w, he, hp⟩ h
    · exact Or.inr hpc
  obtain ⟨p, _, hpO, hpV⟩ := hc _ _ hO hV hsub hin hout
  exact hpV (image_mono Metric.ball_subset_closedBall hpO)

end IGBlueprint.Lib.N26_3
