import IGBlueprint.S28GraphData
import IGBlueprint.S24Order

/-! The statement of node 28.3 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 28.3. -/
abbrev n28_3 : Prop :=
  ∀ (k α β : ℝ) (hk : flowing k) (ha : -chi k < α),
    let p := Seed.flow k α β
    p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
    ∀ U m, properData U m → ProperGraph p U m ∧
      ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U

end IGBlueprint.Lib.Stm
