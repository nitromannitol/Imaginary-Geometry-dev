import IGBlueprint.Lib.N27_1Seq
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1Locality
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N27_1_TestVersions

/-! 27.1: a conditional law can be replaced under extra conditioning. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric


theorem ReceiverReplace {Ω G Y X : Type} [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace Y]
    [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → G} {Xv : Ω → X} {J M : Kernel G X}
    [IsMarkovKernel J] [IsMarkovKernel M] (hj : Given P F Xv J) (hm : Given P F Xv M)
    {R : Ω → Y} (hr : Given P (fun ω => (F ω,R ω)) Xv (fun q => J q.1)) :
    Given P (fun ω => (F ω,R ω)) Xv (fun q => M q.1) := by
  refine ⟨hr.1, hr.2.1, (M.measurable.comp measurable_fst).aemeasurable,
    Eventually.of_forall fun q => (inferInstance : IsProbabilityMeasure (M q.1)),
    fun A B hA hB => ?_⟩
  rw [hr.2.2.2.2 A B hA hB]
  exact lintegral_congr_ae (ae_restrict_of_ae (TestVersions hj hm hB))

end IGBlueprint.Lib.N27_1
