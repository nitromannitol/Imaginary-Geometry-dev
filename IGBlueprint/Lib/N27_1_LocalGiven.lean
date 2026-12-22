import IGBlueprint.Lib.N27_1_LocalAverage
import IGBlueprint.Lib.N27_1_PromoteLocal
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N25_1GermLimit
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_2CutCoupling
import IGBlueprint.Lib.GivenOutput

/-! 27.1: one kernel serves both the local and the full conditioning. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_1

theorem LocalGiven {Ω Z Y D : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y]
    [MeasurableSpace D] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → Z} {X : Ω → Y} {L : Z → D} (hl : Measurable L)
    {Q : Kernel D Z} [IsMarkovKernel Q] (hq : Given P (L ∘ F) F Q)
    {J : Kernel Z Y} [IsMarkovKernel J] (hj : Given P F X J)
    (hc : CondIndepGivenKernel P X F L Q) :
    ∃ M : Kernel D Y, IsMarkovKernel M ∧ Given P (L ∘ F) X M ∧
      Given P F X (fun z => M (L z)) := by

  have hm := LocalAverage hl hq hj
  exact ⟨J ∘ₖ Q, inferInstance, hm, PromoteLocal hl hq hm hc⟩

end IGBlueprint.Lib.N27_1
