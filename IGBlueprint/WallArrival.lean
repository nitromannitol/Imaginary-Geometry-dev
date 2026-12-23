import IGBlueprint.WallArrivalData
import IGBlueprint.CommonGate
import IGBlueprint.Lib.N27_6Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 27.6. Both incident sectors, with the terminal marked history
held fixed. A zero wall gap already stops this stage. -/
theorem n27_6 (p : Seed) (U : Window) (m : ℂ → ℝ) (W : WallCollar)
    (hp : p.good) (hk : p.q < 4) (hu : properData U m) (hw : W.good p U m) :
    Conditional (maximal p U m) Prod.fst Prod.snd (W.landingRule p) := by
  exact Lib.N27_6Fin.n27_6 p U m W hp hk hu hw

end IGBlueprint
