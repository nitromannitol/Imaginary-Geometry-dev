import IGBlueprint.Lib.N27_1Decoder
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N27_1_ReadPosteriorAE
import IGBlueprint.Lib.N27_1_ReadPositiveSet

/-! 27.1: positive posterior mass gives a source with all the sure properties. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem ReadPositiveWitness {Z Y W : Type} [MeasurableSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (M : Kernel Z W) [IsMarkovKernel M] {g : Z × W → Y} (hg : Measurable g)
    {R : Kernel (Z × Y) W} [IsMarkovKernel R] (hR : ∀ z, (M z).map (fun w => (g (z,w), w)) = ((M z).map (fun w => g (z,w))) ⊗ₘ R.sectR z)
    (B : Set (Z × W)) (z : Z) {P : W → Prop} (hp : ∀ᵐ w ∂M z, P w) :
    ∀ᵐ y ∂(M z).map (fun w => g (z,w)), (z,y) ∈ readPositive R B →
      ∃ w, P w ∧ (z,w) ∈ B ∧ g (z,w) = y := by
  filter_upwards [ReadPosteriorAE M hg hR z hp] with y hy hD
  by_contra hn
  have h0 : R (z, y) (Prod.mk z ⁻¹' B) = 0 := by
    refine measure_mono_null (fun w hw => ?_) (ae_iff.1 hy)
    exact fun h => hn ⟨w, h.1, hw, h.2⟩
  exact (ne_of_gt hD) h0

end IGBlueprint.Lib.N27_1
