import IGBlueprint.Lib.PrintedR4ADrift
import InteractingSLE.Frozen.Spec.IsFilteredBrownianReal

/-!
# The coupling fixes the law of the drive of a singular line

`SingularDrive` is `SingularLine` with the driving function and the force points shown:
`singularLine_iff_drive` says so.

The equation of the drive in every coupling is `singular_drive_equation_holds` in
`PrintedR4AGlue`. That every coupling gives the drive the same law is not proved here.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV

/-- `SingularLine` with its driving function `W` and force points `VL`, `VR` given. -/
def SingularDrive (κ α β : ℝ) (b : Steps) (x θ : ℝ) (z : ℂ) {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ)
    (VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ) : Prop :=
  let xL := InteractingSLE.flowLineXL b.value b.changes x
  let xR := InteractingSLE.flowLineXR b.value b.changes x
  let ρL := InteractingSLE.flowLineRhoL κ b.value b.changes x θ
  let ρR := InteractingSLE.flowLineRhoR κ b.value b.changes x θ
  ∃ h' : Ω → HField,
    (∀ ω, InteractingSLE.IsTranslateAddConst x (θ * QuantumZipper.chiC κ) (h ω) (h' ω)) ∧
    Measurable h' ∧
    (∀ᵐ ω ∂P,
      SingularPath xL xR ρL ρR (z - x) (fun t => W t ω) (fun i t => VL i t ω)
        (fun i t => VR i t ω) (ζ ω) ∧
      η ω 0 = x ∧ ContinuousOn (η ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
        InteractingSLE.IsFilling (QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal ω) t)
          ((fun s => η ω s - x) '' Icc 0 t)) ∧
    ∃ hX : InteractingSLE.IsMeasurableKilledDriving W VL VR ζ,
      ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ),
        (∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω) →
        InteractingSLE.IsLocalSet (fun ω => QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal ω)
            ((τ ω).untopD 0 : ℝ≥0)) h' P ∧
          ∀ u : Ω → ℂ → ℝ,
            (∀ ω, InteractingSLE.IsBoundedHarmonicExtension
                (InteractingSLE.forceBoundaryData κ ρL ρR
                  (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
                  (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
                (InteractingSLE.forceJumpSet
                  (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
                  (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
                (u ω)) →
            ∀ φ : LQGMetric.TestOn InteractingSLE.upperHalfPlaneOpens, ∀ᵐ ω ∂P,
              Disjoint (tsupport φ) (QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal ω)
                  ((τ ω).untopD 0 : ℝ≥0)) →
                condExp hτ.measurableSpace P
                    (fun ω' => Complex.exp (Complex.I * (h' ω' φ : ℂ))) ω =
                  Complex.exp (Complex.I * ((∫ w, singularMean κ α β
                      (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0) (u ω) (z - x) w
                        * φ w : ℝ) : ℂ) -
                    (((1 / 2 : ℝ) * InteractingSLE.loewnerGreenEnergy (fun s : ℝ => W s.toNNReal ω)
                      ((τ ω).untopD 0 : ℝ≥0) φ : ℝ) : ℂ))

/-- `SingularDrive` is what `SingularLine` says there is. -/
theorem singularLine_iff_drive (κ α β : ℝ) (b : Steps) (x θ : ℝ) (z : ℂ) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) :
    SingularLine κ α β b x θ z P h η ζ ↔
      ∃ W VL VR, SingularDrive κ α β b x θ z P h η ζ W VL VR := by
  constructor
  · rintro ⟨h', W, VL, VR, h1, h2, h3, h4⟩
    exact ⟨W, VL, VR, h', h1, h2, h3, h4⟩
  · rintro ⟨W, VL, VR, h', h1, h2, h3, h4⟩
    exact ⟨h', W, VL, VR, h1, h2, h3, h4⟩

end IGBlueprint.PrintedIV
