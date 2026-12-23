import IGBlueprint.S28GraphData
import IGBlueprint.S24Order

/-! The statement of node 28.4 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 28.4. -/
abbrev n28_4 : Prop :=
  ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (k θ : ℝ)
    (b : Background) (P : Measure Ω) (z : ι → ℂ) (h : Ω → Fld b.U) (γ : Ω → ι → Ray)
    (hf : SameField b k P z (fun _ => θ) h γ),
    let Z := fun x => geometries b.U z (γ x)
    Recovers P h Z ∧
    (b.U = ⊤ →
      (∀ᵐ x ∂P, ∀ i j, z i ≠ z j → coalesce k θ (z i) (z j) (γ x i) (γ x j)) ∧
      (denseList b.U z → Recovers P Z h))

end IGBlueprint.Lib.Stm
