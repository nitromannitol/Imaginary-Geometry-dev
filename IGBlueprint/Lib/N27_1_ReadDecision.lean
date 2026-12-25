import IGBlueprint.Lib.N27_1Decoder
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N27_1_ReadPositiveHit
import IGBlueprint.Lib.N27_1_ReadPositiveWitness

/-! 27.1: a Borel decision read from the observation alone. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem ReadDecision {Z Y W : Type} [MeasurableSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (M : Kernel Z W) [IsMarkovKernel M] {g : Z × W → Y} (hg : Measurable g)
    {B : Set (Z × W)} (hB : MeasurableSet B) :
    ∃ D : Set (Z × Y), MeasurableSet D ∧ ∀ z,
      (∀ᵐ w ∂M z, (z,w) ∈ B → (z,g (z,w)) ∈ D) ∧
      ∀ P : W → Prop, (∀ᵐ w ∂M z, P w) →
        ∀ᵐ y ∂(M z).map (fun w => g (z,w)), (z,y) ∈ D →
          ∃ w, P w ∧ (z,w) ∈ B ∧ g (z,w) = y := by
  obtain ⟨R, hR, he⟩ := ReadDisintegrate M hg
  haveI := hR
  exact ⟨readPositive R B, ReadPositiveSet R hB, fun z =>
    ⟨ReadPositiveHit M hg he hB z, fun P hp => ReadPositiveWitness M hg he B z hp⟩⟩

end IGBlueprint.Lib.N27_1
