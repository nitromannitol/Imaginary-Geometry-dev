import IGBlueprint.Lib.PrintedP4UnionFullDef

/-!
# The mean is known to the record, with whole interior lines

`UnionMeanFull` is `UnionMeanKnown` for the records `fullRec`, in which a stop may give the whole
interior line. It is a statement only. What is proved here: it contains `UnionMeanKnown`, and with
`UnionLawFull` it gives the law of the field given the pieces alone.
-/

set_option autoImplicit false
-- the hypotheses keep the names they have in the theorems
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

/-- **The mean is known to the record**, stopped and whole flow lines. -/
def UnionMeanFull : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ), flowing k → ∀ (b : Steps), b.valid →
  ∀ (h : Ω → HField), InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
    HasLawOn P h b.law →
  ∀ (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
  ∀ (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ) (w : Fin N → Bool),
    (∀ j, AEMeasurable (σ j) P) → (∀ j, AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    (∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => ((fun l : {l : Fin N // l < j} => fullRec η ζ z γ k θ ξ σ ρ w l.1 ω),
        linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}) →
    (∀ j i, ξ j = .inr i → w j = false → ∀ t : ℝ, Known P
      (observed (fun ω => ((fun l : {l : Fin N // l < j} => fullRec η ζ z γ k θ ξ σ ρ w l.1 ω),
        rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t}) →
  ∀ (M : Ω → HField), AEMeasurable M P →
    (∀ᵐ ω ∂P, HarmonicDist (M ω) (fullRest η z γ k θ ξ σ ρ w ω)) →
    GreenGiven P
      (readSigma P (fun ω => (fun j => fullRec η ζ z γ k θ ξ σ ρ w j ω, M ω))) h M
      (fullRest η z γ k θ ξ σ ρ w) →
    BoundaryNarrow x φ →
    ∀ χ : HTest, ∃ F : StopRecord N → ℝ, Measurable F ∧
      ∀ᵐ ω ∂P, M ω χ = F (fun j => fullRec η ζ z γ k θ ξ σ ρ w j ω)

/-- With no whole line it is `UnionMeanKnown`. -/
theorem unionMeanKnown_of_full (H' : UnionMeanFull) : UnionMeanKnown := by
  intro Ω _ p q N P _ k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ hσ hρ hσζ hord M hM hharm
    hgreen hnar χ
  exact H' P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ (fun _ => false) hσ hρ hσζ hord.1
    (fun j i hj _ t => hord.2 j i hj t) M hM hharm hgreen hnar χ

/-- The law of the field given the stopped and whole lines alone. -/
theorem unionLawFull_record (L : UnionLawFull) (K : UnionMeanFull)
    {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ) (w : Fin N → Bool)
    (hσ : ∀ j, AEMeasurable (σ j) P) (hρ : ∀ j, AEMeasurable (ρ j) P)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (hb1 : ∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => ((fun l : {l : Fin N // l < j} => fullRec η ζ z γ k θ ξ σ ρ w l.1 ω),
        linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t})
    (hb2 : ∀ j i, ξ j = .inr i → w j = false → ∀ t : ℝ, Known P
      (observed (fun ω => ((fun l : {l : Fin N // l < j} => fullRec η ζ z γ k θ ξ σ ρ w l.1 ω),
        rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t})
    (hnar : BoundaryNarrow x φ) :
    AEMeasurable (fun ω j => fullRec η ζ z γ k θ ξ σ ρ w j ω) P ∧
      ∃ M : Ω → HField, AEMeasurable M P ∧
        (∀ χ : HTest, ∃ F : StopRecord N → ℝ, Measurable F ∧
          ∀ᵐ ω ∂P, M ω χ = F (fun j => fullRec η ζ z γ k θ ξ σ ρ w j ω)) ∧
        (∀ᵐ ω ∂P, HarmonicDist (M ω) (fullRest η z γ k θ ξ σ ρ w ω)) ∧
        GreenGiven P (readSigma P (fun ω j => fullRec η ζ z γ k θ ξ σ ρ w j ω)) h M
          (fullRest η z γ k θ ξ σ ρ w) := by
  obtain ⟨hR, M, hM, hharm, hgreen⟩ :=
    L P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ w hσ hρ hσζ hb1 hb2
  have hF := K P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ w hσ hρ hσζ hb1 hb2 M hM hharm
    hgreen hnar
  refine ⟨hR, M, hM, hF, hharm, ?_⟩
  rwa [readSigma_record_pair P (fun ω j => fullRec η ζ z γ k θ ξ σ ρ w j ω) M hF] at hgreen

end IGBlueprint.PrintedIV
