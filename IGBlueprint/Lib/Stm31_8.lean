import IGBlueprint.S31InverseData

/-! The statement of node 31.8 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 31.8. -/
abbrev n31_8 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {U : Window} (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ)
    (z : ℕ → ℂ) (h : Ω → Fld U) (γ : Ω → ℕ → Ray) (ha : denseRays P m k θ z h γ),
    let Y := fun x => geometries U z (γ x)
    ((¬∃ i : ℤ, 2/(4-k) = i) → Recovers P Y h) ∧
    ∀ φ w δ, differentAngles θ φ → denseRays P m k φ w h δ →
      Recovers P (fun x => (Y x,geometries U w (δ x))) h

end IGBlueprint.Lib.Stm
