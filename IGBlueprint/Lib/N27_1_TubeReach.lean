import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N27_1_WindowTube
import IGBlueprint.Lib.N27_1_BridgeCrosscut
import Mathlib.Topology.MetricSpace.Thickening
import IGBlueprint.Lib.N27_1_TubePoints

/-! 27.1: each point of a route window sees an interior route point. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem TubeReach {w : C(ℝ, ℂ)} {r : ℝ} (hr : 0 < r)
    (hw : MapsTo w (Ioo 0 1) IGBlueprint.H) {z : ℂ} (hz : z ∈ points (routeObs w r)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, z ∈ ball (w t) r ∧
      ball (w t) r ∩ IGBlueprint.H ⊆ points (routeObs w r) := by
  rw [(TubePoints w r).1] at hz ⊢
  obtain ⟨v, ⟨u, hu, rfl⟩, huz⟩ := mem_thickening_iff.1 hz.1
  have hc : ContinuousAt (fun t => dist z (w t)) u :=
    (continuous_const.dist w.continuous).continuousAt
  have hev : ∀ᶠ t in 𝓝 u, dist z (w t) < r := hc.eventually_lt_const huz
  have hcl : u ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hu
  obtain ⟨t, ht, htd⟩ := ((mem_closure_iff_frequently.1 hcl).and_eventually hev).exists
  exact ⟨t, ht, mem_ball.2 htd, fun x hx => ⟨mem_thickening_iff.2
    ⟨w t, ⟨t, Ioo_subset_Icc_self ht, rfl⟩, mem_ball.1 hx.1⟩, hx.2⟩⟩

end IGBlueprint.Lib.N27_1
