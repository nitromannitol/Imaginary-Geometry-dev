import IGBlueprint.PrintedR4AJointLawStmt

/-!
# The joint law of the field, the driving function and the lifetime of a singular line

All three are measurable. The line itself is fixed by the driving function, so this is the form in
which an almost sure property is carried from one coupling to every coupling.

Form of `SingularLine` used here: continuity of the line and of the drive is asked before the
lifetime only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-- The field, the driving function at finitely many times before the lifetime, and the lifetime
have the same law in any two couplings. -/
def SingularDriveJointLaw (κ α β x θ : ℝ) (z : ℂ) (b : Steps) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ)
    (VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ)
    (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (h' : Ω' → HField)
    (η' : Ω' → ℝ≥0 → ℂ) (ζ' : Ω' → ℝ≥0∞) (W' : ℝ≥0 → Ω' → ℝ)
    (VL' : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω' → ℝ)
    (VR' : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω' → ℝ),
    Measurable h → HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) →
    Measurable h' → HasLawOn P' h' (gffLaw hWin (mirrorMean b α β z)) →
    SingularDrive κ α β b x θ z P h η ζ W VL VR →
    SingularDrive κ α β b x θ z P' h' η' ζ' W' VL' VR' →
    ∀ (n : ℕ) (t : Fin n → ℝ≥0) (A : Set (Fin n → ℝ)) (B : Set HField),
      MeasurableSet A → MeasurableSet B →
      P {ω | h ω ∈ B ∧ (∀ i, (t i : ℝ≥0∞) < ζ ω) ∧ (fun i => W (t i) ω) ∈ A} =
        P' {ω | h' ω ∈ B ∧ (∀ i, (t i : ℝ≥0∞) < ζ' ω) ∧ (fun i => W' (t i) ω) ∈ A}

def SingularDriveJointLawStmt : Prop :=
  ∀ (κ α β x θ : ℝ) (z : ℂ) (b : Steps), flowing κ → 0 < z.im → b.valid →
    AreaRate κ α β x θ z b → SingularDriveJointLaw κ α β x θ z b

end IGBlueprint.PrintedIV
