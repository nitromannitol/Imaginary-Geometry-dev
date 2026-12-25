import IGBlueprint.Lib.PrintedP8dLiftMain

/-!
# A zero boundary field off a line, known modulo a period

If a field of the plane has, given a stopped line, the characters of the zero boundary field off the
line at all resonant tests, then one can add a measurably chosen multiple of the period such that it
has those characters at all tests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-- The multiple of the period is a measurable function of the line and the field. -/
theorem zeroBoundary_lift (P0 : ℝ) (hP0 : 0 < P0) :
    ∃ I : Curve × PlaneField → ℤ, Measurable I ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (H : Ω → Curve) (Y : Ω → PlaneField), AEMeasurable H P → AEMeasurable Y P →
      (∀ᵐ x ∂P, IsCompact (offSet (H x)) ∧ IsConnected (offSet (H x)) ∧ (offSet (H x)).Nontrivial) →
      (∀ φ : PlaneTest, resonant P0 φ →
        condExp (readSigma P H) P (fun x => cis (Y x φ)) =ᵐ[P]
          fun x => charGaussian 0 (greenCov (offSet (H x))ᶜ φ φ)) →
      ∀ φ : PlaneTest,
        condExp (readSigma P H) P
            (fun x => cis (shift (Y x) ((I (H x, Y x) : ℝ) * P0) φ)) =ᵐ[P]
          fun x => charGaussian 0 (greenCov (offSet (H x))ᶜ φ φ) :=
  zeroBoundary_lift_of P0 hP0

end IGBlueprint.PrintedIV
