import IGBlueprint.Lib.N27_1Seq
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1Locality
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N27_1_PairGiven

/-! 27.1: events read jointly from the conditioning value and the output. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric


theorem ReceiverEvent {Ω Z X : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace X] [Nonempty X]
    {P : Measure Ω} [IsFiniteMeasure P] {Z₀ : Ω → Z} {E : Ω → X}
    {M : Kernel Z X} [IsMarkovKernel M] (hm : Given P Z₀ E M)
    {A : Set (Z × X)} (ha : MeasurableSet A) :
    Measurable (fun z => M z (Prod.mk z ⁻¹' A)) ∧
    ∀ B, MeasurableSet B →
      P (Z₀ ⁻¹' B ∩ {ω | (Z₀ ω,E ω) ∈ A}) =
        ∫⁻ ω in Z₀ ⁻¹' B, M (Z₀ ω) (Prod.mk (Z₀ ω) ⁻¹' A) ∂P := by
  have hp := PairGiven hm
  have heq : ∀ z, (Kernel.id ×ₖ M) z A = M z (Prod.mk z ⁻¹' A) :=
    fun z => Kernel.id_prod_apply' M z ha
  refine ⟨by simpa only [heq] using Kernel.measurable_coe (Kernel.id ×ₖ M) ha, fun B hB => ?_⟩
  exact (hp.2.2.2.2 B A hB ha).trans (lintegral_congr fun ω => heq (Z₀ ω))

end IGBlueprint.Lib.N27_1
