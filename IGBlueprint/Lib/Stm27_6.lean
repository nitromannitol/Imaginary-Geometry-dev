import IGBlueprint.WallArrivalData
import IGBlueprint.CommonGate

/-! The statement of node 27.6 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 27.6. -/
abbrev n27_6 : Prop :=
  ∀ (p : Seed) (U : Window) (m : ℂ → ℝ) (W : WallCollar)
    (hp : p.good) (hk : p.q < 4) (hu : properData U m) (hw : W.good p U m),
    Conditional (maximal p U m) Prod.fst Prod.snd (W.landingRule p)

end IGBlueprint.Lib.Stm
