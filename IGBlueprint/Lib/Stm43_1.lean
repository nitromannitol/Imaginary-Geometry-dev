import IGBlueprint.HalfRays

/-! The statement of node 43.1 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 43.1. -/
abbrev n43_1 : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (z : ℕ → ℂ) (hk : flowing k) (hb : b.valid)
    (hr : (b.word k 0 θ).ready) (hz : denseList hWin z),
    (∀ n, HalfVersion k θ b (z n) (halfRay k θ b (z n))) ∧
    (∀ᵐ h ∂b.law, (boundarySample k θ b h).interiorPieces id
      (geometries hWin z (fun n => halfRay k θ b (z n) h))) ∧
    conditionalHelpers k θ

end IGBlueprint.Lib.Stm
