import IGBlueprint.Lib.P4R1DKnown
import IGBlueprint.Lib.PrintedP4R1DAny
import IGBlueprint.Lib.PrintedP4UnionMany
import IGBlueprint.Lib.PrintedP4UnionValuesMany

/-!
# The mean off the traces is known to the record

`union_mean_known` and `union_law_record`, from the theorems themselves: first on standard Borel
spaces (`union_mean_known_std`), then on every probability space. They rest on two statements which are still
typed with `sorry` here: `one_sided_ends_many` (the ends of the components of the complement of
the traces) and `line_banked_real` (the heights of a boundary line where it touches the real line),
the second through `union_values_many`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

/-- **The mean is known to the record**, on a standard Borel space. -/
theorem union_mean_known_std : UnionMeanKnownStd :=
  IGBlueprint.Lib.P4R1D.union_mean_known_std_of @union_law_many @union_values_many
    @one_sided_ends_many

/-- **The mean is known to the record.** -/
theorem union_mean_known : UnionMeanKnown :=
  union_mean_known_of_std union_mean_known_std

/-- **Law of the union of several stopped flow lines**, given the pieces alone. -/
theorem union_law_record {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (hσ : ∀ j, AEMeasurable (σ j) P) (hρ : ∀ j, AEMeasurable (ρ j) P)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (hord : AdaptedStops P η ζ z γ k θ ξ σ ρ) (hnar : BoundaryNarrow x φ) :
    AEMeasurable (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω) P ∧
      ∃ M : Ω → HField, AEMeasurable M P ∧
        (∀ χ : HTest, ∃ F : StopRecord N → ℝ, Measurable F ∧
          ∀ᵐ ω ∂P, M ω χ = F (fun j => stopRec η ζ z γ k θ ξ σ ρ j ω)) ∧
        (∀ᵐ ω ∂P, HarmonicDist (M ω) (manyRest η z γ k θ ξ σ ρ ω)) ∧
        GreenGiven P (readSigma P (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω)) h M
          (manyRest η z γ k θ ξ σ ρ) := by
  obtain ⟨hrec, M, hM, hharm, hgreen⟩ := union_law_many P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ
    ξ σ ρ hσ hρ hσζ hord
  have hF := union_mean_known P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ hσ hρ hσζ hord M hM
    hharm hgreen hnar
  rw [readSigma_record_pair P _ M hF] at hgreen
  exact ⟨hrec, M, hM, hF, hharm, hgreen⟩

end IGBlueprint.PrintedIV
