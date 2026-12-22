import IGBlueprint.S29SpacingData

/-! The statement of node 29.14 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 29.14. -/
abbrev n29_14 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (γ : Ω → Fin 3 → Ray)
    (hg : RayFamily (.plane (Seed.flow 2 (chi 2) 0).r) (.flow 2 (chi 2) 0)
      P (fun _ => 0) ![0,π,2*π] h γ),
    let p := Seed.flow 2 (chi 2) 0
    p.ρ = 2 ∧ p.r = 4*lam 2 ∧ coneWord p (2*π*p.σ) = .adjacent 0 0 ∧
    ∀ᵐ x ∂P, (Ray.limitPath ⊤ 0 (γ x 0)).Simple ∧
      ∃ l : Lens, l.based p 0 (γ x 0) ∧
      (∀ j : Lens, j.based p 0 (γ x 0) → j.dom = l.dom) ∧
      twoRegions (l.transit p (2*π) (γ x 2)) (l.transit p π (γ x 1))

end IGBlueprint.Lib.Stm
