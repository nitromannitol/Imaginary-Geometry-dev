import IGBlueprint.S76Welding
import IGBlueprint.Lib.N76_4Root

/-! Node 76.4, welding a diagonal bridge. The statement is here and not in `S76Welding`, because its proof
in `Lib.N76_4Root` uses node 76.3, which is proved there. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
theorem n76_4 (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q) :
    (∀ t, Measurable (bridgeConfiguration t)) ∧
    (∀ R, bridgeBeads γ T ℓ P q R →
      (∀ᵐ D ∂ R, ∀ n, (D n).1 ∈ Ioo 0 T → (D n).2.goodMark γ) ∧
      ∀ A : BeadSequence → Curve, (∀ᵐ D ∂ R, diagonalWeld γ ℓ D T (A D)) →
        AEMeasurable A R ∧ Recovers R (bridgeConfiguration T) A) ∧
    ∃ (R : Measure BeadSequence) (A : BeadSequence → Curve),
      bridgeBeads γ T ℓ P q R ∧ AEMeasurable A R ∧ Recovers R (bridgeConfiguration T) A ∧
      (∀ᵐ D ∂ R, diagonalWeld γ ℓ D T (A D)) ∧
      (R.map A).map invertedReverse = R.map A :=
  IGBlueprint.Lib.N76_4.root @n76_3 γ W T ℓ hγ hW hT hℓ P q hP hq

end IGBlueprint
