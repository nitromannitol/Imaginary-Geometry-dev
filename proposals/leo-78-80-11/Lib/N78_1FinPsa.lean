import IGBlueprint.Lib.N78_1FinGeo
import IGBlueprint.Lib.N78_1FinRlv

/-! Node 78.1: `stubs_ae` and `pair_support_ae` of `PairAtRealLevels-STATEMENT.lean` under their names in the name space `E3`. The theorem
`retained_measurable` of that file has the name of the one of `MovingLaw.lean` (`N78_1FinGeo`), so it stays `Lib.N77_5Rlv.retained_measurable`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

theorem stubs_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) : StubsAE P u :=
  Lib.N77_5Rlv.stubs_ae p P hp hP u

theorem pair_support_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) : PairSupportAE p P u :=
  Lib.N77_5Rlv.pair_support_ae p P hp hP u

end IGBlueprint.E3
