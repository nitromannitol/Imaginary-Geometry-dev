import IGBlueprint.Lib.N27_1Decoder
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N27_1_ReadDisintegrate

/-! 27.1: under the posterior, a sure property holds and the reading is the observed one. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem ReadPosteriorAE {Z Y W : Type} [MeasurableSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (M : Kernel Z W) [IsMarkovKernel M] {g : Z × W → Y} (hg : Measurable g)
    {R : Kernel (Z × Y) W} [IsMarkovKernel R] (hR : ∀ z, (M z).map (fun w => (g (z,w), w)) = ((M z).map (fun w => g (z,w))) ⊗ₘ R.sectR z)
    (z : Z) {P : W → Prop} (hp : ∀ᵐ w ∂M z, P w) :
    ∀ᵐ y ∂(M z).map (fun w => g (z,w)), ∀ᵐ w ∂R (z,y), P w ∧ g (z,w) = y := by
  have hf : Measurable (fun w => (g (z, w), w)) :=
    (hg.comp measurable_prodMk_left).prodMk measurable_id
  have h1 : ∀ᵐ x ∂(M z).map (fun w => (g (z, w), w)), P x.2 ∧ g (z, x.2) = x.1 := by
    refine N21_2.ae_map_pred_standard (p := fun x : Y × W => P x.2 ∧ g (z, x.2) = x.1) hf ?_
    filter_upwards [hp] with w hw using ⟨hw, rfl⟩
  rw [hR z] at h1
  exact Measure.ae_ae_of_ae_compProd h1

end IGBlueprint.Lib.N27_1
