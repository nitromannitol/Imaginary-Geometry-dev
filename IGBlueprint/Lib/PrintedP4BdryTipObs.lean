import IGBlueprint.Lib.PrintedP4UnionFullThm
import IGBlueprint.Lib.PrintedP4UnionMeanFullDef
import IGBlueprint.Lib.PrintedP4UMFAny
import IGBlueprint.Lib.PrintedP4WholeEnds

/-!
# The field given several stops of one flow line

For stops of one flow line the field is, given the pieces of the line up to these stops, a mean which
is a function of the pieces plus a zero boundary field off the pieces. This is the law of the union of
several lines together with the fact that the mean is known to the record, for a single line, where
the condition on the gaps between boundary lines holds for trivial reasons.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.BdryTip

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ}

/-- The pieces of one line up to the stops `σ j`. -/
def lineRec (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (σ : Fin n → Ω → ℝ≥0∞) (ω : Ω) : Fin n → StopValue :=
  fun j => .inl (σ j ω, linePast η ζ (σ j ω) ω)

/-- The complement in the half plane of the traces held in a record. -/
def recWin (y : Fin n → StopValue) : Window :=
  ⟨QuantumZipper.H \ ⋃ j, closure (recTrace 0 (y j)),
    QuantumZipper.isOpen_H.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)⟩

theorem points_recWin (y : Fin n → StopValue) :
    points (recWin y) = QuantumZipper.H \ ⋃ j, closure (recTrace 0 (y j)) := rfl

theorem recWin_le (y : Fin n → StopValue) : recWin y ≤ hWin := fun _ hz => hz.1

/-- The window of the pieces of a continuous line is the complement of its traces. -/
theorem points_recWin_lineRec (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (σ : Fin n → Ω → ℝ≥0∞) (ω : Ω)
    (hσ : ∀ j, σ j ω ≤ ζ ω) (hc : ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω}) :
    points (recWin (lineRec η ζ σ ω)) = QuantumZipper.H \ ⋃ j, lineSeen η (σ j) ω := by
  rw [points_recWin]
  congr 1
  refine iUnion_congr fun j => ?_
  rw [lineRec, recTrace_inl, closure_linePast η ζ ω _ (hσ j) hc]
  rfl

/-- **The field given the stops of one flow line.** -/
theorem line_obs (P : Measure Ω) [IsProbabilityMeasure P] (k x φ : ℝ) (hk : flowing k) (b : Steps)
    (hb : b.valid) (h : Ω → HField)
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ)
    (σ : Fin n → Ω → ℝ≥0∞) (hσ : ∀ j, AEMeasurable (σ j) P) (hσζ : ∀ j, ∀ᵐ ω ∂P, σ j ω ≤ ζ ω)
    (hb1 : ∀ j (t : ℝ≥0∞), Known P
      (observed (fun ω => ((fun l : {l : Fin n // l < j} => lineRec η ζ σ ω l.1),
        linePast η ζ t ω))) {ω | σ j ω ≤ t}) :
    AEMeasurable (lineRec η ζ σ) P ∧ ∃ M : Ω → HField, AEMeasurable M P ∧
      (∀ χ : HTest, ∃ F : (Fin n → StopValue) → ℝ, Measurable F ∧
        ∀ᵐ ω ∂P, M ω χ = F (lineRec η ζ σ ω)) ∧
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (points (recWin (lineRec η ζ σ ω)))) ∧
      GreenGiven P (readSigma P (lineRec η ζ σ)) h M
        (fun ω => points (recWin (lineRec η ζ σ ω))) := by
  have hcont : ∀ᵐ ω ∂P, ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω} := by
    obtain ⟨_, _, W, _, _, _, _, _, htr⟩ := hη
    filter_upwards [htr] with ω hω
    have h1 := hω.2.1.add (continuousOn_const (c := (x : ℂ)))
    exact h1.congr fun t _ => by simp
  have key := unionLawFull_record unionLawFull_holds (union_mean_full_of oneSidedEndsFull)
    (p := 1) (q := 0) (N := n) P k hk b hb h hh hlaw (fun _ => x) (fun _ => φ) (fun i => i.elim0)
    (fun i => i.elim0) (fun _ => η) (fun _ => ζ) (fun i => i.elim0) (fun _ => hη)
    (fun i => i.elim0) (fun _ => .inl 0) σ (fun _ _ => 0) (fun _ => false) hσ
    (fun _ => aemeasurable_const) (fun j _ _ => hσζ j) (fun j i hi t => hb1 j t)
    (fun j i hi => (nomatch hi)) (fun i i' => by
      rw [Subsingleton.elim i' i]
      exact ⟨fun hlt => absurd hlt (lt_irrefl _), fun hlt => absurd hlt (lt_irrefl _)⟩)
  obtain ⟨hR, M, hM, hF, hharm, hgreen⟩ := key
  have hwin : ∀ᵐ ω ∂P, points (recWin (lineRec η ζ σ ω)) =
      fullRest (fun _ : Fin 1 => η) (fun i : Fin 0 => i.elim0) (fun i => i.elim0) k
        (fun i => i.elim0) (fun _ => .inl 0) σ (fun _ _ => 0) (fun _ => false) ω := by
    filter_upwards [hcont, ae_all_iff.2 hσζ] with ω hc hs
    rw [points_recWin_lineRec η ζ σ ω hs hc]
    rfl
  refine ⟨hR, M, hM, hF, ?_, hgreen.1, hgreen.2.1, fun χ => ?_⟩
  · filter_upwards [hharm, hwin] with ω h1 h2
    rw [h2]
    exact h1
  · refine (hgreen.2.2 χ).trans (hwin.mono fun ω hω => ?_)
    simp only [hω]

end IGBlueprint.PrintedIV.BdryTip
