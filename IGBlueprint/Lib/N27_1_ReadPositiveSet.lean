import IGBlueprint.Lib.N27_1Decoder
import IGBlueprint.Lib.N21_2AeDescendPred

/-! 27.1: the set of observations where an event has positive posterior mass. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def readPositive {Z Y W : Type} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace W]
    (R : Kernel (Z × Y) W) (B : Set (Z × W)) : Set (Z × Y) :=
  {p | 0 < R p (Prod.mk p.1 ⁻¹' B)}

theorem ReadPositiveSet {Z Y W : Type} [MeasurableSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (R : Kernel (Z × Y) W) [IsMarkovKernel R] {B : Set (Z × W)} (hB : MeasurableSet B) :
    MeasurableSet (readPositive R B) := by
  have hm : Measurable (fun q : (Z × Y) × W => (q.1.1, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact measurableSet_lt measurable_const
    (Kernel.measurable_kernel_prodMk_left (κ := R) (hm hB))

end IGBlueprint.Lib.N27_1
