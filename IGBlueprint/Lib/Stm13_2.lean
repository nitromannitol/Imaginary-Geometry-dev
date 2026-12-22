import IGBlueprint.Bridges

/-! The statement of node 13.2 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 13.2. -/
abbrev n13_2 : Prop :=
  ∀ (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (n : ℝ) (hn : p.clearEnds n) (e : StubPair) (he : e.inside half n),
    (∀ x y, whole.admitted e n x → whole.admitted e n y →
      CommonPart (p.K k x) (p.K k y) ∧
      CommonPart ((p.K k x).map shields) ((p.K k y).map shields)) ∧
    (∀ s : Shields, let G : Channel := some s
                    usable s → e.inside G.region n → G.R p k e ≪ whole.R p k e) ∧
    ∀ ε : ℝ, 0 < ε → 0 < ((p.Q k).map (takeStubs n)) {f | e.dist f < ε}

end IGBlueprint.Lib.Stm
