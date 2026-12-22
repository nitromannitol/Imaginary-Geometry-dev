import IGBlueprint.S56BanksData

/-! The statement of node 56.3 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 56.3. -/
abbrev n56_3 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ),
    ∀ᵐ x ∂P, ∀ i j : ℤ,
      let a := sheets p (θ 0) (γ x 0) i
      let b := sheets p (θ 1) (γ x 1) j
      a.chartLaw p.q b ∧ b.chartLaw p.q a

end IGBlueprint.Lib.Stm
