import IGBlueprint.Lib.N27_1Decoder
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N27_1_ReadJoint

/-! 27.1: one kernel disintegrating the source over the reading, for every parameter. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem ReadDisintegrate {Z Y W : Type} [MeasurableSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (M : Kernel Z W) [IsMarkovKernel M] {g : Z × W → Y} (hg : Measurable g) :
    ∃ R : Kernel (Z × Y) W, IsMarkovKernel R ∧
      ∀ z, (M z).map (fun w => (g (z,w), w)) = ((M z).map (fun w => g (z,w))) ⊗ₘ R.sectR z := by
  obtain ⟨N, hN, hNe⟩ := ReadJoint M hg
  haveI := hN
  refine ⟨N.condKernel, inferInstance, fun z => ?_⟩
  have h : N.fst ⊗ₖ N.condKernel = N := N.disintegrate N.condKernel
  have hfst : N.fst z = (M z).map (fun w => g (z, w)) := by
    have hs : Measurable (fun w => (g (z, w), w)) :=
      (hg.comp measurable_prodMk_left).prodMk measurable_id
    rw [Kernel.fst_apply, hNe, Measure.map_map measurable_fst hs]
    rfl
  calc (M z).map (fun w => (g (z, w), w)) = N z := (hNe z).symm
    _ = (N.fst ⊗ₖ N.condKernel) z := by rw [h]
    _ = N.fst z ⊗ₘ N.condKernel.sectR z := Kernel.compProd_apply_eq_compProd_sectR _ _ _
    _ = _ := by rw [hfst]

end IGBlueprint.Lib.N27_1
