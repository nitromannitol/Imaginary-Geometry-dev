import IGBlueprint.Lib.N79_1FedPtdStp

/-! # 79.1: the rule for two lines, at a contact with the flat side only -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1FedPtd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.AnnularCut (halfDisc)

/-- **Part (chordal): `StayRule` where `L'` is at a real point at the time `σ₂`.** This is the only case that `lateDoor_of_parts` needs. -/
def StayEdge : Prop := ∀ q : ℝ, flowing q → ∀ (v : ℝ) (n : ℤ) (c ε y c' ε' y' : ℚ), 0 < ε → 0 < ε' → |(c' : ℝ) - c| + ε' ≤ ε → |(y : ℝ) - c| < ε → |(y' : ℝ) - c'| < ε' →
  ((N79_1FedPsd.flat (v - n * (2 * π * chi q))).word q (-(y : ℝ)) 0).ready → ((N79_1FedPsd.flat v).word q (-(y' : ℝ)) 0).ready →
    ∀ᵐ h ∂(N79_1FedPsd.flat v).law,
      let g := restrictField (halfDisc c ε) h
      let L := flatLine q (v - n * (2 * π * chi q)) c ε y (shift g (-(n * (2 * π * chi q))))
      let L' := flatLine q v c' ε' y' (restrictField (halfDisc c' ε') g)
      ∀ σ₁ σ₂ : ℝ, 0 ≤ σ₁ → σ₁ < σ₂ → σ₂ < 1 → (∃ x : ℝ, L'.run σ₂ = pt x) → (∀ σ ∈ Icc σ₁ σ₂, L'.run σ ∈ L.trace) →
        ∃ σ₃, σ₂ < σ₃ ∧ σ₃ ≤ 1 ∧ ∀ σ ∈ Icc σ₂ σ₃, L'.run σ ∈ L.trace

theorem stayEdge_of_rule (h : StayRule) : StayEdge := fun q hq v n c ε y c' ε' y' h1 h2 h3 h4 h5 h6 h7 =>
  (h q hq v n c ε y c' ε' y' h1 h2 h3 h4 h5 h6 h7).mono fun _ H σ₁ σ₂ a b c _ d => H σ₁ σ₂ a b c d

end IGBlueprint.Lib.N79_1FedPtd
