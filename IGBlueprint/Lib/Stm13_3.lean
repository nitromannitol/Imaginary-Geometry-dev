import IGBlueprint.Bridges

/-! The statement of node 13.3 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 13.3. -/
abbrev n13_3 : Prop :=
  ∀ (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (n : ℝ) (hn : p.clearEnds n) (ν : Measure Curve) (J : Measure (Curve × Shields))
    (hj : IsProbabilityMeasure J) (hx : J.map Prod.fst = ν) (hm : ∀ᵐ x ∂ν, Middle x)
    (hK : Given J Prod.fst Prod.snd (fun x => (p.K k x).map shields))
    (hH : Given J Prod.snd Prod.fst (p.redraw k)),
    whole.conditioned p k n ν

end IGBlueprint.Lib.Stm
