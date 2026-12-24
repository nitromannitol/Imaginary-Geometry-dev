import IGBlueprint.Lib.PrintedP4UnionFullDef

/-!
# The free tip of an interior line when whole lines are given: the statement

`UnionTipGermFull` is `union_free_tip_germ_many` with stops that give a whole line. No stop of the
line whose tip is looked at gives the whole line.
-/

set_option autoImplicit false
-- the hypotheses keep the names they have in the theorems
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

variable {p q N : ℕ}

/-- The traces, stopped or whole, of the lines other than the interior line `i`. -/
def otherSeenFull {Ω : Type} (η : Fin p → Ω → ℝ≥0 → ℂ) (z : Fin q → ℂ) (γ : Fin q → Ω → Ray)
    (k : ℝ) (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞)
    (ρ : Fin N → Ω → ℝ) (w : Fin N → Bool) (i : Fin q) (ω : Ω) : Set ℂ :=
  ⋃ (l : Fin N) (_ : ξ l ≠ .inr i), fullSeen η z γ k θ ξ σ ρ w l ω

/-- **An interior line at its free tip**, among stopped and whole flow lines. -/
def UnionTipGermFull : Prop :=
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
    (∀ j l : Fin N, j < l → ξ j = ξ l → w j = false → w l = false → ∀ᵐ ω ∂P, ρ j ω ≤ ρ l ω) →
  ∀ (j : Fin N) (i : Fin q), ξ j = .inr i → (∀ l : Fin N, j < l → ξ l ≠ .inr i) →
    (∀ l : Fin N, ξ l = .inr i → w l = false) →
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      ρ j ω ∈ A.I → A.pos (ρ j ω) ∉ otherSeenFull η z γ k θ ξ σ ρ w i ω →
        tipGerm (z i) (γ i ω) k (θ i) (h ω) (otherSeenFull η z γ k θ ξ σ ρ w i ω)
          (fullRest η z γ k θ ξ σ ρ w ω) (ρ j ω)

/-- With no whole line it is `union_free_tip_germ_many`. -/
theorem unionTipGermMany_of_full (H' : UnionTipGermFull) : UnionTipGermMany := by
  intro Ω _ p q N P _ k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ hσ hρ hσζ hord hmono j i hj
    hlast
  exact H' P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ (fun _ => false) hσ hρ hσζ hord.1
    (fun j i hj _ t => hord.2 j i hj t) (fun j l h1 h2 _ _ => hmono j l h1 h2) j i hj hlast
    (fun _ _ => rfl)

end IGBlueprint.PrintedIV
