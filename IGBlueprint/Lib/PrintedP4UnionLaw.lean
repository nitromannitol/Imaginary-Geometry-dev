import IGBlueprint.Boundary
import IGBlueprint.DiskMean
import IGBlueprint.RayFamilies
import IGBlueprint.Traversals

/-!
# The law of the union of a boundary flow line and an interior flow line

Statements only. A boundary flow line `η` of angle `φ` from `x`, with lifetime `ζ`, and an interior
flow line `γ` of angle `θ` from `z`, both of the same field `h` in the upper half plane, are stopped
at `σ` (capacity time of `η`) and `τ` (ray time of `γ`). The orders allowed are: one line is stopped
at a stopping time of its own past, then the other at a stopping time of its past together with the
first stopped line. Given the two stopped traces, `h` is a zero boundary GFF off their union plus a
mean which is harmonic there and known to the record.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [MeasurableSpace Ω]

/-- The boundary line up to time `t`: the lifetime if it is over by `t` (otherwise `⊤`), and the
path stopped at `t` and at the lifetime, at rational times. The path after `ζ` is never read. -/
def linePast (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (t : ℝ≥0∞) (ω : Ω) :
    ℝ≥0∞ × (ℚ≥0 → ℂ) :=
  (if ζ ω ≤ t then ζ ω else ⊤,
    fun q => η ω (min (min ((q : ℝ≥0) : ℝ≥0∞) t) (ζ ω)).toNNReal)

/-- The interior line up to ray time `t`: its lifted logarithm at rational times. -/
def rayPast (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (t : ℝ) (ω : Ω) : ℚ → ℂ := fun q =>
  if min (q : ℝ) t ∈ (Passage.ray hWin z (γ ω) k θ).I
  then Ray.logPath (around hWin z) (γ ω) (min (q : ℝ) t) else 0

/-- The record: the two stopping times and the two stopped lines. -/
def unionRec (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (z : ℂ) (γ : Ω → Ray) (k θ : ℝ)
    (σ : Ω → ℝ≥0∞) (τ : Ω → ℝ) (ω : Ω) :
    (ℝ≥0∞ × ℝ) × (ℝ≥0∞ × (ℚ≥0 → ℂ)) × (ℚ → ℂ) :=
  ((σ ω, τ ω), linePast η ζ (σ ω) ω, rayPast z γ k θ (τ ω) ω)

/-- The complement in the half plane of the two stopped traces. -/
def unionRest (η : Ω → ℝ≥0 → ℂ) (z : ℂ) (γ : Ω → Ray) (k θ : ℝ)
    (σ : Ω → ℝ≥0∞) (τ : Ω → ℝ) (ω : Ω) : Set ℂ :=
  let A := Passage.ray hWin z (γ ω) k θ
  H \ (closure (η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ ω}) ∪ closure (A.pos '' (A.I ∩ Iic (τ ω))))

/-- The boundary line is stopped first, at a stopping time of its own past; the interior line is
stopped then, at a stopping time of its past together with the stopped boundary line. -/
def LineThenRay (P : Measure Ω) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (z : ℂ) (γ : Ω → Ray)
    (k θ : ℝ) (σ : Ω → ℝ≥0∞) (τ : Ω → ℝ) : Prop :=
  (∀ t : ℝ≥0∞, Known P (observed (linePast η ζ t)) {ω | σ ω ≤ t}) ∧
    ∀ t : ℝ, Known P
      (observed (fun ω => (σ ω, linePast η ζ (σ ω) ω, rayPast z γ k θ t ω))) {ω | τ ω ≤ t}

/-- The interior line is stopped first, at a stopping time of its own past; the boundary line is
stopped then, at a stopping time of its past together with the stopped interior line. -/
def RayThenLine (P : Measure Ω) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (z : ℂ) (γ : Ω → Ray)
    (k θ : ℝ) (σ : Ω → ℝ≥0∞) (τ : Ω → ℝ) : Prop :=
  (∀ t : ℝ, Known P (observed (rayPast z γ k θ t)) {ω | τ ω ≤ t}) ∧
    ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => (τ ω, rayPast z γ k θ (τ ω) ω, linePast η ζ t ω))) {ω | σ ω ≤ t}

/-- **Law of the union.** Given the record, `h` is a zero boundary GFF off the two stopped traces
plus a mean which is harmonic off them and known to the record. -/
theorem union_law (P : Measure Ω) [IsProbabilityMeasure P]
    (k x φ θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ)
    (σ : Ω → ℝ≥0∞) (τ : Ω → ℝ) (hσ : AEMeasurable σ P) (hτ : AEMeasurable τ P)
    (hσζ : ∀ᵐ ω ∂P, σ ω ≤ ζ ω)
    (hord : LineThenRay P η ζ z γ k θ σ τ ∨ RayThenLine P η ζ z γ k θ σ τ) :
    AEMeasurable (unionRec η ζ z γ k θ σ τ) P ∧
      ∃ M : Ω → HField,
        (∀ᵐ ω ∂P, HarmonicDist (M ω) (unionRest η z γ k θ σ τ ω)) ∧
        GreenGiven P (readSigma P (unionRec η ζ z γ k θ σ τ)) h M
          (unionRest η z γ k θ σ τ) := by
  sorry

/-- The same law given the record **and** the mean. This says less than `union_law`: it does not
say that the mean is known to the record. -/
theorem union_law_joint (P : Measure Ω) [IsProbabilityMeasure P]
    (k x φ θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ)
    (σ : Ω → ℝ≥0∞) (τ : Ω → ℝ) (hσ : AEMeasurable σ P) (hτ : AEMeasurable τ P)
    (hσζ : ∀ᵐ ω ∂P, σ ω ≤ ζ ω)
    (hord : LineThenRay P η ζ z γ k θ σ τ ∨ RayThenLine P η ζ z γ k θ σ τ) :
    AEMeasurable (unionRec η ζ z γ k θ σ τ) P ∧
      ∃ M : Ω → HField, AEMeasurable M P ∧
        (∀ᵐ ω ∂P, HarmonicDist (M ω) (unionRest η z γ k θ σ τ ω)) ∧
        GreenGiven P (readSigma P (fun ω => (unionRec η ζ z γ k θ σ τ ω, M ω))) h M
          (unionRest η z γ k θ σ τ) := by
  sorry

end IGBlueprint.PrintedIV
