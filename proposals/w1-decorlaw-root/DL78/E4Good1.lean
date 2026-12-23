import IGBlueprint.Lib.N78_ObsChart
import IGBlueprint.Lib.N78_RcvGood

/-!
Part of the piece `goodOn_of_trueData` (PiecesData): the clauses of `OuterObservation.good` which need no geometry of the
receivers. On `Base` the two observed lines end at the pole, the disk chart exists, and the seed disks are as required; the
marks `jumps` are sorted in one turn whatever the lines are.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3



namespace Datum




end Datum


#print axioms base_off
#print axioms chart_of_base
#print axioms Datum.jumps_sorted
#print axioms receivers_disjoint_of_base

end IGBlueprint.E3
