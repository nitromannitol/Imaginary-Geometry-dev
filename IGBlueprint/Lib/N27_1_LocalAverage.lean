import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N25_1GermLimit
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_2CutCoupling
import IGBlueprint.Lib.GivenOutput

/-! 27.1: averaging the full kernel over the local conditional law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_1

theorem LocalAverage {Ω Z Y D : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y]
    [MeasurableSpace D] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → Z} {X : Ω → Y} {L : Z → D} (hl : Measurable L)
    {Q : Kernel D Z} [IsMarkovKernel Q] (hq : Given P (L ∘ F) F Q)
    {J : Kernel Z Y} [IsMarkovKernel J] (hj : Given P F X J) :
    Given P (L ∘ F) X (J ∘ₖ Q) := by

  refine ⟨hq.1, hj.2.1, (J ∘ₖ Q).measurable.aemeasurable,
    ae_of_all _ fun d => by
      show IsProbabilityMeasure ((J ∘ₖ Q) d)
      infer_instance, fun A B hA hB => ?_⟩
  refine (hj.2.2.2.2 (L ⁻¹' A) B (hl hA) hB).trans ?_
  refine (setLIntegral_given_kernel hq hA (Kernel.measurable_coe J hB)).trans ?_
  exact lintegral_congr fun ω => (Kernel.comp_apply' J Q _ hB).symm

end IGBlueprint.Lib.N27_1
