import IGBlueprint.S33VisitsData
import IGBlueprint.Lib.N2_3Obs

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 28: containing a compact set is a measurable event of the window. -/

namespace IGBlueprint.Lib.N33_2

theorem CompactWindow (K : Set ℂ) (hK : IsCompact K) :
    MeasurableSet {V : Window | K ⊆ points V} :=
  N2_3.measurableSet_subset_window hK

end IGBlueprint.Lib.N33_2
