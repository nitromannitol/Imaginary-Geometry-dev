import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N27_1_WindowTube
import IGBlueprint.Lib.N27_1_BridgeCrosscut
import Mathlib.Topology.MetricSpace.Thickening
import IGBlueprint.Lib.N27_1_TubeReach

/-! 27.1: a route window is a region. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem TubeRegion {w : C(ℝ, ℂ)} {r : ℝ} (hr : 0 < r)
    (hw : MapsTo w (Ioo 0 1) IGBlueprint.H) :
    IsRegion (points (routeObs w r)) := by
  refine ⟨(routeObs w r).isOpen, ?_⟩
  have hSsub : w '' Ioo (0 : ℝ) 1 ⊆ points (routeObs w r) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [(TubePoints w r).1]
    exact ⟨mem_thickening_iff.2 ⟨w t, ⟨t, Ioo_subset_Icc_self ht, rfl⟩, by simpa using hr⟩, hw ht⟩
  have hSc : IsPreconnected (w '' Ioo (0 : ℝ) 1) :=
    isPreconnected_Ioo.image _ w.continuous.continuousOn
  have hne : (w '' Ioo (0 : ℝ) 1).Nonempty := (nonempty_Ioo.2 zero_lt_one).image _
  refine ⟨hne.mono hSsub, ?_⟩
  obtain ⟨x, hx⟩ := hne
  refine isPreconnected_of_forall x fun z hz => ?_
  obtain ⟨t, ht, hzb, hsub⟩ := TubeReach hr hw hz
  have hH : Convex ℝ IGBlueprint.H := convex_halfSpace_im_gt 0
  have hzH : z ∈ IGBlueprint.H := by rw [(TubePoints w r).1] at hz; exact hz.2
  exact ⟨w '' Ioo (0 : ℝ) 1 ∪ (ball (w t) r ∩ IGBlueprint.H), union_subset hSsub hsub,
    Or.inl hx, Or.inr ⟨hzb, hzH⟩, IsPreconnected.union (w t) ⟨t, ht, rfl⟩
      ⟨mem_ball_self hr, hw ht⟩ hSc ((convex_ball _ _).inter hH).isPreconnected⟩

end IGBlueprint.Lib.N27_1
