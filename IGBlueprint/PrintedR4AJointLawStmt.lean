import IGBlueprint.Lib.PrintedP4CoveredBeforeCut
import IGBlueprint.Lib.PrintedR4ADriveStmt

/-!
# The joint law of the field and a singular line

The statement that field and line have the same joint law in every coupling, under one property
of the curve: the area of its neighbourhoods is small against the logarithm of their width.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-- **A property of the drive**, proved in `Lib/PrintedP4AreaRateEnd` for `α > -χ`: along the scales
`2 ^ (-n)`, `n` times the area of the neighbourhood of an initial piece of the line tends to zero. -/
def AreaRate (κ α β x θ : ℝ) (z : ℂ) (b : Steps) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ)
    (VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ),
    Measurable h → HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) →
    SingularDrive κ α β b x θ z P h η ζ W VL VR →
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
      Tendsto (fun n : ℕ => (n : ℝ≥0∞) * volume (Metric.thickening ((1 / 2 : ℝ) ^ n)
        (η ω '' Icc 0 t))) atTop (𝓝 0)

/-- The field and finitely many points of the line have the same law in any two couplings. -/
def SingularJointLaw (κ α β x θ : ℝ) (z : ℂ) (b : Steps) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (h' : Ω' → HField)
    (η' : Ω' → ℝ≥0 → ℂ) (ζ' : Ω' → ℝ≥0∞),
    Measurable h → HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) →
    Measurable h' → HasLawOn P' h' (gffLaw hWin (mirrorMean b α β z)) →
    SingularLine κ α β b x θ z P h η ζ → SingularLine κ α β b x θ z P' h' η' ζ' →
    ∀ (n : ℕ) (t : Fin n → ℝ≥0) (A : Set (Fin n → ℂ)) (B : Set HField),
      MeasurableSet A → MeasurableSet B →
      P {ω | h ω ∈ B ∧ (∀ i, (t i : ℝ≥0∞) < ζ ω) ∧ (fun i => η ω (t i)) ∈ A} =
        P' {ω | h' ω ∈ B ∧ (∀ i, (t i : ℝ≥0∞) < ζ' ω) ∧ (fun i => η' ω (t i)) ∈ A}

def SingularJointLawStmt : Prop :=
  ∀ (κ α β x θ : ℝ) (z : ℂ) (b : Steps), flowing κ → 0 < z.im → b.valid →
    AreaRate κ α β x θ z b → SingularJointLaw κ α β x θ z b

end IGBlueprint.PrintedIV
