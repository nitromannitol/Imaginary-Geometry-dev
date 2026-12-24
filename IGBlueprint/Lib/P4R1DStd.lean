import IGBlueprint.Lib.PrintedP4Parts

/-!
# The mean is known to the record, on a standard Borel space

The statement `UnionMeanKnown` with the one more assumption that the probability space is standard
Borel. It does not give `UnionMeanKnown`, which is for every space.
-/

set_option autoImplicit false
-- the hypotheses keep the names they have in the theorems
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

/-- `UnionMeanKnown` on a standard Borel space. -/
def UnionMeanKnownStd : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {p q N : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P]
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
    (hord : AdaptedStops P η ζ z γ k θ ξ σ ρ)
    (M : Ω → HField) (hM : AEMeasurable M P)
    (hharm : ∀ᵐ ω ∂P, HarmonicDist (M ω) (manyRest η z γ k θ ξ σ ρ ω))
    (hgreen : GreenGiven P
      (readSigma P (fun ω => (fun j => stopRec η ζ z γ k θ ξ σ ρ j ω, M ω))) h M
      (manyRest η z γ k θ ξ σ ρ)),
    BoundaryNarrow x φ →
    ∀ χ : HTest, ∃ F : StopRecord N → ℝ, Measurable F ∧
      ∀ᵐ ω ∂P, M ω χ = F (fun j => stopRec η ζ z γ k θ ξ σ ρ j ω)

end IGBlueprint.PrintedIV
