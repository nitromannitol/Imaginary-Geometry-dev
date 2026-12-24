import IGBlueprint.Lib.PrintedP4UnionFullDef
import IGBlueprint.Lib.PrintedP4BankedIn
import IGBlueprint.Lib.PrintedP4OneSidedMany

/-!
# Whole interior lines: the two inputs of the mean, statements

`UnionValuesWhole`: at every point of a whole interior line, the mean of the field given the pieces
has the flow line values of that line on each side where a half disk fits into the complement of all
the traces. Stops, records and traces are those of `UnionLawFull`.

`OneSidedEndsFull`: `one_sided_ends_many`, where each interior line is either stopped or whole. A
whole line may run to infinity without meeting the real line, so its trace with the real line has
components which are not compact. The one-sided ends are read at one component `K` of the union of the
traces and the real line if `K` is compact, and otherwise at the union of all the components which are
not compact (`wideSet`, which holds the real line).

Statements only.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N62_8Fin

/-- **Values of the mean on whole lines.** `G` is any sigma-algebra which contains the pieces, `M` any
field harmonic off all the traces which is the mean of `h` given `G`. No stopping property of the
times is asked. -/
def UnionValuesWhole : Prop :=
  ∀ {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {p q N : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P], G ≤ mΩ →
  ∀ (k : ℝ), flowing k → ∀ (b : Steps), b.valid →
  ∀ (h : Ω → HField), InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
    HasLawOn P h b.law →
  ∀ (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i)) →
  ∀ (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ) (w : Fin N → Bool),
    (∀ j, AEMeasurable (σ j) P) → (∀ j, AEMeasurable (ρ j) P) →
    (∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) →
    AEMeasurable (fun ω j => fullRec η ζ z γ k θ ξ σ ρ w j ω) P →
    readSigma P (fun ω j => fullRec η ζ z γ k θ ξ σ ρ w j ω) ≤ G →
  ∀ (M : Ω → HField),
    (∀ᵐ ω ∂P, HarmonicDist (M ω) (fullRest η z γ k θ ξ σ ρ w ω)) →
    GreenGiven P G h M (fullRest η z γ k θ ξ σ ρ w) →
    ∀ᵐ ω ∂P, ∀ j i, ξ j = .inr i → w j = true →
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      ∀ r ∈ A.I, BankedIn k (M ω) A (fullRest η z γ k θ ξ σ ρ w ω) r

/-- The points of `F` whose component in `F` is not compact. -/
def wideSet (F : Set ℂ) : Set ℂ := {x ∈ F | ¬ IsCompact (connectedComponentIn F x)}

/-- **One-sided finiteness for several lines, stopped or whole**, at one boundary continuum. A line
with `w j = true` is whole: its trace is the closure of the whole line and every time of the line has a
side chart. -/
def OneSidedEndsFull : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (k : ℝ), flowing k → ∀ (b : Steps), b.valid →
  ∀ (h : Ω → HField), InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
    HasLawOn P h b.law →
  ∀ (x φ : Fin p → ℝ), (∀ i i', NarrowGap (x i) (x i') (φ i) (φ i')) →
  ∀ (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray),
    (∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) →
    (∀ j, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z j) (θ j) h (γ j)) →
    ∀ᵐ ω ∂P, ∀ s : Fin p → ℝ≥0∞, (∀ i, s i ≤ ζ i ω) → ∀ (t : Fin q → ℝ) (w : Fin q → Bool),
      let A := fun j => Passage.ray hWin (z j) (γ j ω) k (θ j)
      let B := fun i => boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
      let U := (⋃ i, closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s i})) ∪
        ⋃ j, closure ((A j).pos '' (if w j then (A j).I else (A j).I ∩ Iic (t j)))
      let F := U ∪ range Complex.ofReal
      ∀ z₀ ∈ H \ U,
        let V := connectedComponentIn (H \ U) z₀
        ∀ a ∈ closure V ∩ F,
          CollarOneSided A (fun j => if w j then (A j).I else (A j).I ∩ Iio (t j)) B
            (fun i => {r ∈ (B i).I | (B i).pos r ∈ η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) < s i}}) U b.changes V
            (connectedComponentIn
              (if IsCompact (connectedComponentIn F a) then connectedComponentIn F a else wideSet F)ᶜ z₀)

end IGBlueprint.PrintedIV
