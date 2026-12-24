import IGBlueprint.Lib.PrintedP4UnionMany
import IGBlueprint.Lib.PrintedP4BankedIn

/-!
# The mean of the field given several stopped flow lines: its values on every side chart

Statement only. `p` boundary flow lines and `q` interior flow lines, stopped one after another, as in
`union_law_many`. The mean `M` is any field which is harmonic off all the traces and is the mean of `h`, with zero
boundary noise off the traces, given a sigma-algebra `G` which contains the pieces. No stopping property of the
times is asked here.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

variable {p q N : ℕ}

/-- **Values of the mean, several lines.** For every stop, at every point of the piece it has drawn, the mean has the
flow line values of that line on each side where a half disk fits into the complement of all the traces. The point
may lie on other traces too, and it may lie on the real line. On the real line off all the traces the mean has the
boundary data of `h`. -/
theorem union_values_many {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hGm : G ≤ mΩ)
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (X : Fin p → Ω → Curve) (hXm : ∀ i, AEMeasurable (X i) P)
    (hX : ∀ i, ∀ᵐ ω ∂P, X i ω = completedTrace (η i ω) (ζ i ω))
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (hσ : ∀ j, AEMeasurable (σ j) P) (hρ : ∀ j, AEMeasurable (ρ j) P)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (hrec : AEMeasurable (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω) P)
    (hG : readSigma P (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω) ≤ G)
    (M : Ω → HField)
    (hharm : ∀ᵐ ω ∂P, HarmonicDist (M ω) (manyRest η z γ k θ ξ σ ρ ω))
    (hmean : GreenGiven P G h M (manyRest η z γ k θ ξ σ ρ)) :
    ∀ᵐ ω ∂P,
      let V := manyRest η z γ k θ ξ σ ρ ω
      (∀ j i, ξ j = .inr i →
        let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
        ∀ r ∈ A.I, r < ρ j ω → BankedIn k (M ω) A V r) ∧
      (∀ j i, ξ j = .inl i →
        let B := boundaryPassage k (φ i) (X i ω)
        ∀ r ∈ B.I, B.pos r ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ j ω} → BankedIn k (M ω) B V r) ∧
      (∀ y : ℝ, (∀ j, (y : ℂ) ∉ stopTrace η z γ k θ ξ σ ρ j ω) → y ∉ b.changes →
        Tendsto (hvalue (M ω)) (𝓝[V] (y : ℂ)) (𝓝 (b.value y))) := by
  sorry

end IGBlueprint.PrintedIV
