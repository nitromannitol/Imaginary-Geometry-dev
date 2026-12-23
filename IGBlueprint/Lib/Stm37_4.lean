import IGBlueprint.S37ResponsesData
import IGBlueprint.SlitViews

/-! The statement of node 37.4 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 37.4. -/
abbrev n37_4 : Prop :=
  ∀ {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω]
    (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω) (hd : d.valid P m),
    let Y := fun x => (d.second x,d.h x)
    ∃ (L : OpenPath → Measure Ray) (K : Ray → Measure (MaxPair U)),
      Given P d.seen d.first L ∧ Given P d.first Y K ∧
      (∀ᵐ a ∂P.map d.first, SlitFace.system p (d.θ 0) (d.θ 1) a (K a)) ∧
      Given P d.seen Y (fun z => (L z).bind K)

end IGBlueprint.Lib.Stm
