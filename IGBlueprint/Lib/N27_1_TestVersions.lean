import IGBlueprint.Lib.N27_1Seq
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1Locality
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N27_1_FitUniqueness

/-! 27.1: two versions of a conditional law agree on each event. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric


theorem TestVersions {Ω G X : Type} [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → G} {Xv : Ω → X} {J M : Kernel G X}
    [IsMarkovKernel J] [IsMarkovKernel M] (hj : Given P F Xv J) (hm : Given P F Xv M)
    {B : Set X} (hb : MeasurableSet B) :
    ∀ᵐ ω ∂P, J (F ω) B = M (F ω) B := by
  have ht := FitUniqueness (P := P) (X := F) hj.1 MeasurableSet.univ
    (f := fun y => J y B) (g := fun y => M y B) (J.measurable_coe hb) (M.measurable_coe hb)
    (fun A hA _ => (hj.2.2.2.2 A B hA hb).symm.trans (hm.2.2.2.2 A B hA hb))
  filter_upwards [ht] with ω h using h (mem_univ _)

end IGBlueprint.Lib.N27_1
