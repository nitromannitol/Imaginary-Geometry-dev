import IGBlueprint.Lib.N27_1_HitOpen
import IGBlueprint.Lib.N27_1_WindowCodeInj
import IGBlueprint.Lib.N27_1Decoder
import IGBlueprint.Lib.N3_2ChartGraph
import IGBlueprint.Lib.N27_1_WindowMask

/-! 27.1: reading the field on the route window is measurable. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def tubeRead (U : ℕ → Window) (p : HitCode) (T : HField) : ViewSpace U :=
  fun n => if U n ≤ hitObs p then restrictField (U n) T else 0

theorem TubeReadMeas {U : ℕ → Window} (hU : viewBasis U) :
    Measurable (fun x : HitCode × HField => tubeRead U x.1 x.2) := by
  refine measurable_pi_iff.2 fun n => ?_
  exact Measurable.ite ((WindowMask (U n)).preimage measurable_fst)
    ((N2_3R.measurable_restrictField (hU.1 n)).comp measurable_snd) measurable_const

end IGBlueprint.Lib.N27_1
