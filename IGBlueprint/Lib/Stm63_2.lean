import IGBlueprint.S63GapData

/-! The statement of node 63.2 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 63.2. -/
abbrev n63_2 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ) (B : Ω → PlaneList) (hK : narrow K) (hB : PlaneList.law (dual K) P B),
    recordRead (dual K) ∧
    ∀ᵐ x ∂P, ∀ i j, let d := Host.mk K (B x) i j;
                      d.clean → ∀ s e l, d.receives s e l

end IGBlueprint.Lib.Stm
