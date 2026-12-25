import IGBlueprint.Lib.N27_1Decoder
import IGBlueprint.Lib.N21_2AeDescendPred

/-! 27.1: the joint law of a reading and its source, as a kernel. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem ReadJoint {Z Y W : Type} [MeasurableSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (M : Kernel Z W) [IsMarkovKernel M] {g : Z × W → Y} (hg : Measurable g) :
    ∃ N : Kernel Z (Y × W), IsMarkovKernel N ∧
      ∀ z, N z = (M z).map (fun w => (g (z,w), w)) := by
  have hf : Measurable (fun x : Z × W => (g x, x.2)) := hg.prodMk measurable_snd
  have hs : ∀ z, Measurable (fun w => (g (z, w), w)) := fun z => hf.comp measurable_prodMk_left
  have hm : Measurable (fun z => (M z).map (fun w => (g (z, w), w))) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have e : (fun z => ((M z).map fun w => (g (z, w), w)) B) =
        fun z => M z (Prod.mk z ⁻¹' ((fun x : Z × W => (g x, x.2)) ⁻¹' B)) :=
      funext fun z => Measure.map_apply (hs z) hB
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left (hf hB)
  exact ⟨⟨fun z => (M z).map (fun w => (g (z, w), w)), hm⟩, ⟨fun z =>
    (Measure.isProbabilityMeasure_map_iff (hs z).aemeasurable).2 inferInstance⟩, fun _ => rfl⟩

end IGBlueprint.Lib.N27_1
