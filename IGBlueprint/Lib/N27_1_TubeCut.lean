import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N27_1_WindowTube
import IGBlueprint.Lib.N27_1_BridgeCrosscut
import Mathlib.Topology.MetricSpace.Thickening
import IGBlueprint.Lib.N27_1_TubePoints

/-! 27.1: a crosscut inside the tube of a route window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem TubeCut {w : C(ℝ, ℂ)} {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : y ≠ 0) (h0 : w 0 = 0) (h1 : w 1 = (y : ℂ))
    (hw : MapsTo w (Ioo 0 1) IGBlueprint.H) :
    ∃ c : Curve, Crosscut half c ∧ c.start = pt 0 ∧ c.finish = realPt y ∧
      c.trace ⊆ tubeOf (routeObs w r) := by
  have hSc : IsConnected (w '' Ioo (0 : ℝ) 1) :=
    (isConnected_Ioo zero_lt_one).image _ w.continuous.continuousOn
  have hO : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ routeTube w r := fun t ht =>
    mem_thickening_iff.2 ⟨w t, ⟨t, ht, rfl⟩, by simpa using hr⟩
  have hsub : w '' Ioo (0 : ℝ) 1 ⊆ routeTube w r ∩ IGBlueprint.H := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hO t (Ioo_subset_Icc_self ht), hw ht⟩
  have hcl : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ closure (w '' Ioo (0 : ℝ) 1) := fun t ht =>
    image_closure_subset_closure_image w.continuous
      ⟨t, by rw [closure_Ioo zero_ne_one]; exact ht, rfl⟩
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨c, hc, hs, hf, htr⟩ := BridgeCrosscut (O := routeTube w r)
    (show IsOpen (routeTube w r) from isOpen_thickening) hSc hsub hy
    (by simpa only [h0] using hcl 0 m0) (by simpa only [h1] using hcl 1 m1)
    (show (0 : ℂ) ∈ routeTube w r by simpa only [h0] using hO 0 m0)
    (show (y : ℂ) ∈ routeTube w r by simpa only [h1] using hO 1 m1)
  exact ⟨c, hc, hs, hf, htr.trans (TubePoints w r).2.2⟩

end IGBlueprint.Lib.N27_1
