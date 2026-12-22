import IGBlueprint.S31InverseData

/-! The statement of node 31.9 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 31.9. -/
abbrev n31_9 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {U : Window} (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ)
    (z : ℕ → ℂ) (h : Ω → Fld U) (γ : Ω → ℕ → Ray) (ha : denseRays P m k θ z h γ)
    (hk : k ≠ 2),
    Recovers P (fun x => geometries U z (γ x)) h

end IGBlueprint.Lib.Stm
