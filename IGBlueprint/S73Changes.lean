import IGBlueprint.S73ChangesData
import IGBlueprint.S23
import IGBlueprint.LogDriving
import IGBlueprint.Lib.N73_1Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
theorem n73_1 (q ρ₀ μ₀ ρ₁ μ₁ : ℝ) (hq : 0 < q ∧ q < 4)
    (h₀ : -2 < ρ₀) (h₁ : -2 < ρ₁)
    (h : (avoid q ≤ ρ₀ ∧ avoid q ≤ ρ₁) ∨ (ρ₀ < avoid q ∧ ρ₁ < avoid q)) :
    ∃ P : ℕ → Measure PlaneRay, (∀ n, switchedPlaneLaw q ρ₀ μ₀ ρ₁ μ₁ n (P n)) ∧
      let H := fun n => (P n).map PlaneRay.path
      let A := if avoid q ≤ ρ₀ then properCurves ∩ {c | c.Simple} else properCurves
      curveTightOn H properCurves ∧
      (∀ (f : ℕ → ℕ) (R : Measure Curve), StrictMono f → curveWeakLimit (H ∘ f) R →
        R ≪ wpTrace q ρ₁ μ₁) ∧
      (∀ s : Bool, curveTightOn
        (fun n => (H n).map (fun c => c.map (dilation (Real.exp (if s then n else -(n : ℝ)))))) A) ∧
      ∀ Q : ℕ → Measure Curve, (∀ n, IsProbabilityMeasure (Q n) ∧
        (Q n).map invertedReverse = Q n) → uniformlyL2 Q H →
          (wpTrace q ρ₁ μ₁).map invertedReverse = wpTrace q ρ₁ μ₁ := by
  exact Lib.N73_1Fin.n73_1 q ρ₀ μ₀ ρ₁ μ₁ hq h₀ h₁ h

end IGBlueprint
