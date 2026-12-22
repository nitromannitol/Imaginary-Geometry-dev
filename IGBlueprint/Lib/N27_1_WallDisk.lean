import IGBlueprint.Lib.N21_3ExtLog

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N21_3

/-- The reciprocal coordinate maps the wall domain univalently into the punctured disk (27.1, card 214). -/
theorem WallDisk {b : PlaneRay} {s : ℝ} {f : ℂ → ℂ}
    (hb : reciprocalDisk (b.trace s) s (b.inv s))
    (hd : DifferentiableOn ℂ f IGBlueprint.H) (hi : InjOn f IGBlueprint.H)
    (hm : MapsTo f IGBlueprint.H (b.exterior s)) :
    DifferentiableOn ℂ (b.jCoord s ∘ f) IGBlueprint.H ∧
      InjOn (b.jCoord s ∘ f) IGBlueprint.H ∧
      (∀ w ∈ IGBlueprint.H, (b.jCoord s ∘ f) w ≠ 0) ∧
      MapsTo (b.jCoord s ∘ f) IGBlueprint.H (ball (0 : ℂ) 1) := by
  refine ⟨(N21_3.differentiableOn_jCoord hb).comp hd hm, ?_, ?_, ?_⟩
  · intro x hx w hw h
    apply hi hx hw
    have h' := congrArg (chart (b.inv s)) h
    simp only [Function.comp_apply] at h'
    rwa [N21_3.chart_jCoord hb (hm hx), N21_3.chart_jCoord hb (hm hw)] at h'
  · intro w hw h
    exact (N21_3.jCoord_mem hb (hm hw)).2 h
  · intro w hw
    exact (N21_3.jCoord_mem hb (hm hw)).1

end IGBlueprint.Lib.N27_1
