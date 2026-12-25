import IGBlueprint.Lib.PrintedP16SameAtInfinityTail

/-!
# The mean variation between the conditional law and the plane field far away
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric

variable {Ω : Type} [MeasurableSpace Ω] {r : ℝ}

/-- The variation between the parts outside a disc is integrable. -/
theorem integrable_tv_part (hr : 0 < r) (R : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    (κ : Kernel Ω (WPField r)) (W : Measure (WPField r)) [IsMarkovKernel κ]
    [IsProbabilityMeasure W] :
    Integrable (fun x => tv ((κ x).map fun h => h.part (remote R))
      (W.map fun h => h.part (remote R))) μ := by
  have hpm : Measurable fun h : WPField r => h.part (remote R) :=
    IGBlueprint.Lib.N25_7Fin.measurable_part hr _
  refine Integrable.of_bound (measurable_tv_part hr R κ W).aestronglyMeasurable 1
    (Eventually.of_forall fun x => ?_)
  have : IsProbabilityMeasure ((κ x).map fun h => h.part (remote R)) :=
    (Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (W.map fun h => h.part (remote R)) :=
    (Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).2 inferInstance
  rw [Real.norm_eq_abs, abs_of_nonneg IGBlueprint.Lib.N25_2.tv_nonneg]
  exact tv_le_one _ _

/-- Dominated convergence for the variation between the parts outside a disc. -/
theorem tendsto_integral_tv_part (hr : 0 < r) (μ : Measure Ω) [IsFiniteMeasure μ]
    (κ : Kernel Ω (WPField r)) (W : Measure (WPField r)) [IsMarkovKernel κ]
    [IsProbabilityMeasure W]
    (h : ∀ᵐ x ∂μ, Tendsto (fun R => tv ((κ x).map fun h => h.part (remote R))
      (W.map fun h => h.part (remote R))) atTop (𝓝 0)) :
    Tendsto (fun R => ∫ x, tv ((κ x).map fun h => h.part (remote R))
      (W.map fun h => h.part (remote R)) ∂μ) atTop (𝓝 0) := by
  have key := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (Eventually.of_forall fun R =>
      (integrable_tv_part hr R μ κ W).aestronglyMeasurable)
    (Eventually.of_forall fun R => Eventually.of_forall fun x => by
      have hpm : Measurable fun h : WPField r => h.part (remote R) :=
        IGBlueprint.Lib.N25_7Fin.measurable_part hr _
      have : IsProbabilityMeasure ((κ x).map fun h => h.part (remote R)) :=
        (Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).2 inferInstance
      have : IsProbabilityMeasure (W.map fun h => h.part (remote R)) :=
        (Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).2 inferInstance
      rw [Real.norm_eq_abs, abs_of_nonneg IGBlueprint.Lib.N25_2.tv_nonneg]
      exact tv_le_one _ _)
    (integrable_const 1) h
  simpa only [integral_zero] using key

end IGBlueprint.PrintedIV
