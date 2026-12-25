import IGBlueprint.Lib.PrintedP4UnionFullDef
import IGBlueprint.Lib.PrintedP4UnionFree
import IGBlueprint.Restart
import IGBlueprint.TipGraphs
import IGBlueprint.Couplings

/-!
# The tip of a flow line from the boundary, among stopped and whole flow lines: the statement

The analogue of `UnionTipGermFull` for a line from `ℝ`: time is capacity time and the chart is the
map of the complement of the line's own past (`Stage.unzip`, `Stage.active`).
-/

set_option autoImplicit false
-- the hypotheses keep the names they have in the theorems
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

variable {p q N : ℕ}

/-- A flow line from `x` with driver `W`: the trace moved to `0` and stopped at its lifetime. -/
def bdryStage (W : ℝ≥0 → ℝ) (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (x : ℝ) : Stage :=
  { W := W, V := fun _ _ _ => 0, life := ζ, η := fun t => η (min (t : ℝ≥0∞) ζ).toNNReal - x }

/-- From capacity time `s` the line goes on as the chordal line of the field read in the chart of its
own past: small half disks of the chart lie in `Z`, and the line in the chart, up to the circle of
radius `R`, is the graph of the field in the half disk of radius `2 * R`. -/
def bdryTipGerm (k : ℝ) (a : Stage) (x : ℝ) (h' : HField) (Z : Set ℂ) (s : ℝ≥0) : Prop :=
  ∀ᶠ j : ℕ in atTop,
    let R := (1/2 : ℝ)^j
    (∀ w ∈ halfDisk (2*R), a.unzip s w + x ∈ Z) ∧
    (a.liftedFuture s).through (outerCircle R) =
      capGraph k (Word.bare, R, ⟨hCap (2*R), restrictField (hCap (2*R)) (a.active k h' s)⟩)

/-- The traces, stopped or whole, of the lines other than the boundary line `i`. -/
def otherSeenBdry {Ω : Type} (η : Fin p → Ω → ℝ≥0 → ℂ) (z : Fin q → ℂ) (γ : Fin q → Ω → Ray)
    (k : ℝ) (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞)
    (ρ : Fin N → Ω → ℝ) (w : Fin N → Bool) (i : Fin p) (ω : Ω) : Set ℂ :=
  ⋃ (l : Fin N) (_ : ξ l ≠ .inl i), fullSeen η z γ k θ ξ σ ρ w l ω

/-- **A line from the boundary at its tip**, among stopped and whole flow lines. -/
def UnionBdryTipGermFull : Prop :=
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
    (∀ (j l : Fin N) (i : Fin p), j < l → ξ j = .inl i → ξ l = .inl i →
      ∀ᵐ ω ∂P, σ j ω ≤ σ l ω) →
  ∀ (j : Fin N) (i : Fin p), ξ j = .inl i → (∀ l : Fin N, j < l → ξ l ≠ .inl i) →
    ∃ (h' : Ω → HField) (W : Ω → ℝ≥0 → ℝ),
      (∀ ω, InteractingSLE.IsTranslateAddConst (x i) (φ i * chi k) (h ω) (h' ω)) ∧
      (∀ᵐ ω ∂P, Continuous (W ω) ∧ W ω 0 = 0 ∧
        InteractingSLE.IsGeneratingTrace (W ω) (ζ i ω) (fun t => η i ω t - x i)) ∧
      ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : ℝ≥0∞) = σ j ω → (s : ℝ≥0∞) < ζ i ω → η i ω s ∈ H →
        η i ω s ∉ otherSeenBdry η z γ k θ ξ σ ρ w i ω →
          bdryTipGerm k (bdryStage (W ω) (η i ω) (ζ i ω) (x i)) (x i) (h' ω)
            (H \ otherSeenBdry η z γ k θ ξ σ ρ w i ω) s

end IGBlueprint.PrintedIV
