import IGBlueprint.Boundary
import IGBlueprint.SurveyKernels
import IGBlueprint.Lib.N78_1Small
import InteractingSLE.GFF.LocalSets.Prop38
import InteractingSLE.GFF.LocalSets.SubdomainLaw

/-!
# The four pieces of: the union mean of two boundary flow lines is a function of the two lines

`line_mean_readable` is the case of one line.  `union_off_readable` is the case of two lines, for tests which do not
meet them.  `line_thin` says that the neighbourhoods of a line have small area, and `readable_of_off` removes the
restriction on the tests for local sets with that property.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.LocalSets
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- One boundary flow line: the mean of the zero-boundary part given the line is, pairing by pairing, a measurable
function of the line.  The test may meet the line. -/
theorem line_mean_readable (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X)
    (F : ℂ → ℝ) (hF : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes F)
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hsplit : ∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z)
    (AX : Ω → Set ℂ) (hAX : Measurable[mΩ, hittingSigma] AX)
    (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H)
    (g : Ω → HField) (hg : IsLocalSetMean AX h₀ P g) (ψ : HTest) :
    ∃ Ψ : Curve → ℝ, Measurable Ψ ∧ ∀ᵐ ω ∂P, g ω ψ = Ψ (X ω) := by
  sorry

/-- Two boundary flow lines: for a test which meets neither line, the union mean is a measurable function of the two
lines. -/
theorem union_off_readable (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X Y : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y)
    (F : ℂ → ℝ) (hF : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes F)
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hsplit : ∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z)
    (AX AY : Ω → Set ℂ)
    (hAX : Measurable[mΩ, hittingSigma] AX) (hAY : Measurable[mΩ, hittingSigma] AY)
    (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H)
    (hAYY : ∀ᵐ ω ∂P, AY ω = (Y ω).finiteTrace ∩ QuantumZipper.H)
    (g : Ω → HField) (hg : IsLocalSetMean (fun ω => AX ω ∪ AY ω) h₀ P g)
    (ψ : HTest) :
    ∃ Ψ : Curve × Curve → ℝ, Measurable Ψ ∧
      ∀ᵐ ω ∂P, Disjoint (tsupport ψ) (AX ω ∪ AY ω) → g ω ψ = Ψ (X ω, Y ω) := by
  sorry

/-- The neighbourhoods of a boundary flow line have area at most a power of their width, on compact sets. -/
theorem line_thin (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X) :
    ∀ᵐ ω ∂P, ∀ K : Set ℂ, IsCompact K → K ⊆ QuantumZipper.H →
      IGBlueprint.Lib.N78_1Small.ThinSet ((X ω).finiteTrace ∩ K) := by
  sorry

/-- A local set with small neighbourhoods carries no mass of its mean: if the pairings of the mean with the tests
which miss the set are functions of `Z`, and so is the set, then all pairings are. -/
theorem readable_of_off (P : Measure Ω) [IsProbabilityMeasure P]
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (A : Ω → Set ℂ) (hA : Measurable[mΩ, hittingSigma] A)
    (g : Ω → HField) (hg : IsLocalSetMean A h₀ P g)
    {α : Type} [MeasurableSpace α] (Z : Ω → α) (hZ : AEMeasurable Z P)
    (AZ : α → Set ℂ) (hAZ : Measurable[_, hittingSigma] AZ) (hAAZ : ∀ᵐ ω ∂P, A ω = AZ (Z ω))
    (hthin : ∀ᵐ ω ∂P, ∀ K : Set ℂ, IsCompact K → K ⊆ QuantumZipper.H →
      IGBlueprint.Lib.N78_1Small.ThinSet (A ω ∩ K))
    (hoff : ∀ ψ : HTest, ∃ Ψ : α → ℝ, Measurable Ψ ∧
      ∀ᵐ ω ∂P, Disjoint (tsupport ψ) (A ω) → g ω ψ = Ψ (Z ω))
    (ψ : HTest) :
    ∃ Ψ : α → ℝ, Measurable Ψ ∧ ∀ᵐ ω ∂P, g ω ψ = Ψ (Z ω) := by
  sorry

end IGBlueprint.PrintedIV
