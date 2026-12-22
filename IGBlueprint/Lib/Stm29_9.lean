import IGBlueprint.S29ThreeData

/-! The statement of node 29.9 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 29.9. -/
abbrev n29_9 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 3 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 3 → Ray)
    (hp : p.good) (hk : p.q < 4) (hl : 0 ≤ θ 0)
    (h₁ : θ 0 < θ 1) (h₂ : θ 1 < θ 2) (hr : θ 2 < p.r/p.σ)
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ),
    let X := fun x => γ x 0
    let Z := fun x => ((X x).ground,(X x).companion (γ x 2))
    let C := fun x => (Ray.geometry ⊤ 0 (γ x 0),Ray.geometry ⊤ 0 (γ x 2))
    Recovers P C Z ∧ Recovers P Z C ∧
    Conditional P Z (fun x => (X x).companion (γ x 1)) (MiddleLaw p θ)

end IGBlueprint.Lib.Stm
