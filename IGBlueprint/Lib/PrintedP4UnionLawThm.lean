import IGBlueprint.Lib.PrintedP4UnionLaw

/-!
# The law of the union of a boundary flow line and an interior flow line: the statements

Not proved yet. Kept apart from the definitions so that proved results do not import them.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [MeasurableSpace Ω]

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
