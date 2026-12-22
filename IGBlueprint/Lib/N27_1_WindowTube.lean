import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N25_6CorridorArc
import IGBlueprint.Lib.N17_2Far

/-! 27.1: an arc inside a window lies in its tube. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open InteractingSLE.Foundations.ThetaCurve

def tubeOf (obs : Window) : Region :=
  pt '' interior {z : ℂ | z ∈ IGBlueprint.H → z ∈ points obs}

theorem WindowTube {obs : Window} {w : ℝ → ℂ} {y : ℝ} (hw : IsArcFrom w 0 (y : ℂ))
    (hi : arcInt w ⊆ points obs)
    (he : ∀ u ∈ ({0,y} : Set ℝ), ∃ d > 0, ball (u : ℂ) d ∩ IGBlueprint.H ⊆ points obs) :
    pt '' arc w ⊆ tubeOf obs := by
  refine image_mono ?_
  rintro z ⟨t, ht, rfl⟩
  have key : ∀ u ∈ ({0, y} : Set ℝ),
      (u : ℂ) ∈ interior {z : ℂ | z ∈ IGBlueprint.H → z ∈ points obs} := by
    intro u hu
    obtain ⟨d, hd, h⟩ := he u hu
    exact mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Metric.ball_mem_nhds _ hd)
      fun z hz hH => h ⟨hz, hH⟩)
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, hw.2.2.1]; simpa using key 0 (by simp)
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · rw [h1, hw.2.2.2]; exact key y (by simp)
  have hm : w t ∈ points obs := hi ⟨t, ⟨h0, h1⟩, rfl⟩
  have hsub : points obs ⊆ {z : ℂ | z ∈ IGBlueprint.H → z ∈ points obs} := fun z hz _ => hz
  exact interior_maximal hsub obs.isOpen hm

end IGBlueprint.Lib.N27_1
