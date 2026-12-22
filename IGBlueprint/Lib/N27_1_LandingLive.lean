import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N27_1_ArcSample
import IGBlueprint.Lib.N27_1_ExitWitness

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem LandingLive {b : Passage} {U : Window} {z : ℂ} (hr : liveSample b z) (he : hitsOutside b U)
    {C : Set ℂ} (hc : IsCompact C) (hu : C ⊆ points U) {t : ℝ}
    (hp : b.pos '' (b.I ∩ Iio t) ⊆ C) :
    t ∈ b.I ∧ b.localArc t ∧ Iic t ⊆ b.I ∧ ContinuousOn b.pos (Iic t) ∧
    Tendsto b.pos atBot (𝓝 z) ∧ b.pos t ≠ z := by
  obtain ⟨_, _, hd, hcont, hlim, hloc⟩ := hr
  obtain ⟨u, hu', hout⟩ := he C hu hc
  have htu : t ≤ u := by
    by_contra h
    exact hout (hp ⟨u, ⟨hu', not_le.1 h⟩, rfl⟩)
  have ht : t ∈ b.I := hd u hu' htu
  exact ⟨ht, (hloc t ht).2, hd t ht, hcont.mono (hd t ht), hlim, (hloc t ht).1⟩

end IGBlueprint.Lib.N27_1
