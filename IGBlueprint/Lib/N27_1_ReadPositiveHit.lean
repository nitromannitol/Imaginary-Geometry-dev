import IGBlueprint.Lib.N27_1Decoder
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N27_1_ReadDisintegrate
import IGBlueprint.Lib.N27_1_ReadPositiveSet

/-! 27.1: when an event happens, the observation has positive posterior mass. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem ReadPositiveHit {Z Y W : Type} [MeasurableSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (M : Kernel Z W) [IsMarkovKernel M] {g : Z × W → Y} (hg : Measurable g)
    {R : Kernel (Z × Y) W} [IsMarkovKernel R] (hR : ∀ z, (M z).map (fun w => (g (z,w), w)) = ((M z).map (fun w => g (z,w))) ⊗ₘ R.sectR z)
    {B : Set (Z × W)} (hB : MeasurableSet B) (z : Z) :
    ∀ᵐ w ∂M z, (z,w) ∈ B → (z,g (z,w)) ∈ readPositive R B := by
  have hC : MeasurableSet {q : Y × W | (z, q.2) ∈ B → (z, q.1) ∈ readPositive R B} :=
    MeasurableSet.imp ((measurable_const.prodMk measurable_snd) hB)
      ((measurable_const.prodMk measurable_fst) (ReadPositiveSet R hB))
  have h1 : ∀ᵐ q ∂((M z).map (fun w => g (z, w))) ⊗ₘ R.sectR z,
      (z, q.2) ∈ B → (z, q.1) ∈ readPositive R B := by
    refine Measure.ae_compProd_of_ae_ae hC (Eventually.of_forall fun y => ?_)
    show ∀ᵐ w ∂R (z, y), (z, w) ∈ B → (z, y) ∈ readPositive R B
    by_cases h : (z, y) ∈ readPositive R B
    · exact Eventually.of_forall fun _ _ => h
    · have h0 : R (z, y) (Prod.mk z ⁻¹' B) = 0 := bot_unique (not_lt.1 h)
      refine ae_iff.2 (measure_mono_null (fun w hw => ?_) h0)
      by_contra hn
      exact hw fun hb => absurd hb hn
  rw [← hR z] at h1
  have hf : Measurable (fun w => (g (z, w), w)) :=
    (hg.comp measurable_prodMk_left).prodMk measurable_id
  exact ae_of_ae_map hf.aemeasurable h1

end IGBlueprint.Lib.N27_1
