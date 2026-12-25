import IGBlueprint.S76WeldingData
import MoTWeld.Nodes76
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Distributions.Poisson.Basic

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
theorem n76_3 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure (C(ℝ, ℝ) × PlaneField)) (hP : thinCone γ W P) :
    DiskReadings γ W ∧
    (∀ M : Measure BeadSequence, quantumWedge γ W M →
      wedgeReadings γ M ∧ ∃ q, hasBeadDensities γ M q) ∧
    let R := (zipperOrientedLaw γ W).prod P
    ∃ D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence,
      AEMeasurable D R ∧ quantumWedge γ W (R.map D) ∧
      ∀ᵐ x ∂R, weldedSeam γ (D x) x.1 ∧
        (∀ n, ((D x n).2).resolve γ x.1 x.2.2) ∧
        (∀ n k, (D x n).1 < (D x k).1 →
          ∀ s y z, y ∈ (D x n).2.interval s → z ∈ (D x k).2.interval s →
            (D x n).2.bank s y < (D x k).2.bank s z) := by
  exact MoT.Weld.n76_3 γ W hγ hW P hP

theorem n76_4 (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q) :
    (∀ t, Measurable (bridgeConfiguration t)) ∧
    (∀ R, bridgeBeads γ T ℓ P q R →
      (∀ᵐ D ∂R, ∀ n, (D n).1 ∈ Ioo 0 T → (D n).2.goodMark γ) ∧
      ∀ A : BeadSequence → Curve, (∀ᵐ D ∂R, diagonalWeld γ ℓ D T (A D)) →
        AEMeasurable A R ∧ Recovers R (bridgeConfiguration T) A) ∧
    ∃ (R : Measure BeadSequence) (A : BeadSequence → Curve),
      bridgeBeads γ T ℓ P q R ∧ AEMeasurable A R ∧ Recovers R (bridgeConfiguration T) A ∧
      (∀ᵐ D ∂R, diagonalWeld γ ℓ D T (A D)) ∧
      (R.map A).map invertedReverse = R.map A := by
  sorry

end IGBlueprint
