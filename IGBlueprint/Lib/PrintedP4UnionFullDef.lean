import IGBlueprint.Lib.PrintedP4Parts
import IGBlueprint.Lib.PrintedP4FullDefs

/-!
# The law of the union when whole interior lines are given: the statement

`UnionLawFull` is `union_law_many` with one more kind of stop. A stop with `w j = true` on an
interior line gives the whole line: its record is the lifted logarithm at all live rational times
and its trace is the closure of the whole line. No stopping time is asked of such a stop, and the
stops after it are stopping times given the whole line. `rayWhole` and `rayAll` are those of
`PrintedP4FullDefs`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

variable {Ω : Type} {p q N : ℕ}

/-- The piece given by stop `j`, whole lines included. -/
def fullRec (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (z : Fin q → ℂ)
    (γ : Fin q → Ω → Ray) (k : ℝ) (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q)
    (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ) (w : Fin N → Bool) (j : Fin N) (ω : Ω) :
    StopValue :=
  Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
    (fun i => .inr (if w j then (0, rayWhole (z i) (γ i) k (θ i) ω)
      else (ρ j ω, rayPast (z i) (γ i) k (θ i) (ρ j ω) ω))) (ξ j)

/-- The closed trace of the piece given by stop `j`. -/
def fullSeen (η : Fin p → Ω → ℝ≥0 → ℂ) (z : Fin q → ℂ) (γ : Fin q → Ω → Ray) (k : ℝ)
    (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (w : Fin N → Bool) (j : Fin N) (ω : Ω) : Set ℂ :=
  Sum.elim (fun i => lineSeen (η i) (σ j) ω)
    (fun i => if w j then rayAll (z i) (γ i) k (θ i) ω
      else raySeen (z i) (γ i) k (θ i) (ρ j) ω) (ξ j)

/-- The complement in the half plane of all the given traces. -/
def fullRest (η : Fin p → Ω → ℝ≥0 → ℂ) (z : Fin q → ℂ) (γ : Fin q → Ω → Ray) (k : ℝ)
    (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (w : Fin N → Bool) (ω : Ω) : Set ℂ :=
  H \ ⋃ j, fullSeen η z γ k θ ξ σ ρ w j ω

/-- **Law of the union of stopped and whole flow lines**, given the pieces and the mean. -/
def UnionLawFull : Prop :=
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
    -- each stop on a boundary line is a stopping time of its line and the earlier pieces
    (∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
      (observed (fun ω => ((fun l : {l : Fin N // l < j} => fullRec η ζ z γ k θ ξ σ ρ w l.1 ω),
        linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}) →
    -- the same for each stop on an interior line which does not give the whole line
    (∀ j i, ξ j = .inr i → w j = false → ∀ t : ℝ, Known P
      (observed (fun ω => ((fun l : {l : Fin N // l < j} => fullRec η ζ z γ k θ ξ σ ρ w l.1 ω),
        rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t}) →
    AEMeasurable (fun ω j => fullRec η ζ z γ k θ ξ σ ρ w j ω) P ∧
      ∃ M : Ω → HField, AEMeasurable M P ∧
        (∀ᵐ ω ∂P, HarmonicDist (M ω) (fullRest η z γ k θ ξ σ ρ w ω)) ∧
        GreenGiven P (readSigma P (fun ω => (fun j => fullRec η ζ z γ k θ ξ σ ρ w j ω, M ω))) h M
          (fullRest η z γ k θ ξ σ ρ w)

/-- With no whole line the statement is that of `union_law_many`. -/
theorem unionLawMany_of_full (H' : UnionLawFull) : UnionLawMany := by
  intro Ω _ p q N P _ k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ hσ hρ hσζ hord
  exact H' P k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ (fun _ => false) hσ hρ hσζ hord.1
    (fun j i hj _ t => hord.2 j i hj t)

end IGBlueprint.PrintedIV
