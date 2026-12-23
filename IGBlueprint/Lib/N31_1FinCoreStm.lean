import IGBlueprint.Lib.N31_1FinDefs

/-!
# Node 31.1: three separate pieces of the core estimate, statements

* `CoreNumbers`: the choice of the number `m` of windows and of their relative distance `Λ`. Real numbers only.
* `RecordInt`: the conditional law of the plane field given the ray from `0` up to the capacity time `0`, and the
  integration of an estimate over the records.
* `FieldLaw`: the law of the plane field read from a Gaussian field in the disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N21_2Fin (planeField)

/-- **The choice of the windows.** With `T = 1 + log (1 / ε)`, take `m` and `Λ` of the order of `T`. -/
def CoreNumbers : Prop :=
  ∀ (κ : ℕ) (c₀ p' c C Λ₁ : ℝ), 0 < c₀ → 0 < p' → p' ≤ 1 → 0 < c → 0 < C → ∀ A : ℕ,
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 1 ≤ K * ε ^ A ∨
      ∃ (m : ℕ) (Λ : ℝ), 1 ≤ m ∧ Λ₁ ≤ Λ ∧ ε * (m * Λ) ^ κ ≤ c₀ ∧
        C * m * Real.exp (-c * Λ ^ 2) + (1 - p') ^ m ≤ K * ε ^ A

/-- **The conditional law given the record.** -/
def RecordInt : Prop :=
  ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F → ∀ θ : ℝ,
    let R := fun h : PlaneField => (ray F θ 0 h).absolute 0
    ∃ ν : Kernel PlaneRay PlaneField, IsMarkovKernel ν ∧
      (plaw (sd k)).map (fun h => (R h, h)) = ((plaw (sd k)).map R) ⊗ₘ ν ∧
      (∀ Q : Set PlaneField, (∀ᵐ h ∂plaw (sd k), h ∈ Q) →
        ∀ᵐ h₀ ∂plaw (sd k), ∀ᵐ h ∂ν (R h₀), h ∈ Q) ∧
      (∀ᵐ h₀ ∂plaw (sd k), ∀ᵐ h ∂ν (R h₀), R h = R h₀) ∧
      ∀ (B : Set PlaneField) (b : ℝ≥0∞), NullMeasurableSet B (plaw (sd k)) →
        (∀ᵐ h₀ ∂plaw (sd k), ν (R h₀) B ≤ b) → plaw (sd k) B ≤ b

/-- **The plane field read from the disc field.** -/
def FieldLaw : Prop :=
  ∀ {p : Seed}, p.good → ∀ {e : PlaneRay}, e.generated → ∀ {W : Window}, LQGMetric.ZBAdmissible W →
    points W ⊆ e.exterior 0 →
    (gffLaw dWin ((e.lifted p.ρ 0).harmonic p.q p.C)).map (planeField W e p 0) = gffLaw W (e.extMean p 0)

end IGBlueprint.Lib.N31_1Fin
