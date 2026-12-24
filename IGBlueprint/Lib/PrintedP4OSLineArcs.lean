import IGBlueprint.Lib.PrintedP4OSLine
import IGBlueprint.Lib.PrintedP4OSLineHyp

/-!
# The arcs of the boundary lines

One arc for each line, taken up to its time, and any two of these arcs are apart.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV.OneSidedRays

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint.Lib.N30_1Fin IGBlueprint.PrintedIV.OneSidedCore
open scoped NNReal ENNReal

/-- **The arc of each line.**  A line up to the time `s` is a point, or is covered by one arc in the chart at `z₀`. -/
theorem ae_line_arcs {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p : ℕ}
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law) (x φ : Fin p → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) :
    ∀ᵐ ω ∂P, ∀ z0 ∈ H, ∀ i, ∀ s : ℝ≥0∞, s ≤ ζ i ω → z0 ∉ closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s}) →
      let Y := (boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))).pos
      let K := (fun w => (w - z0)⁻¹) '' closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s})
      (closure (η i ω '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ s})).Subsingleton ∨
        ∃ (c : ℝ) (β : ℝ → ℂ), LineData Y z0 c β ∧
          (∀ u ∈ Ioo 0 c, Y u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < s} ∧ 0 ≤ (Y u).im) ∧
          K ⊆ β '' Icc 0 1 ∧ β '' Icc 0 1 ⊆ insert 0 K := by
  sorry

/-- **Two arcs of lines are apart.** -/
theorem ae_apart_lines (hLP : LinePairFinite) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {p : ℕ} (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law) (x φ : Fin p → ℝ)
    (hgap : ∀ i i', NarrowGap (x i) (x i') (φ i) (φ i'))
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i)) :
    ∀ᵐ ω ∂P, ∀ z0 ∈ H, ∀ i j, ∀ (c c' : ℝ) (β β' : ℝ → ℂ),
      let Y := (boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))).pos
      let Y' := (boundaryPassage k (φ j) (completedTrace (η j ω) (ζ j ω))).pos
      LineData Y z0 c β → LineData Y' z0 c' β' → (∀ u ∈ Ioo 0 c, Y u ≠ z0) → Apart β β' := by
  sorry

end IGBlueprint.PrintedIV.OneSidedRays
