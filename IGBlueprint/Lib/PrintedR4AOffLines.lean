import IGBlueprint.Lib.PrintedR4AOffOuter
import IGBlueprint.Lib.PrintedR4AOffGoOn
import IGBlueprint.Lib.PrintedR4APassages
import IGBlueprint.Lib.PrintedR4AHalfDisc

/-!
# Where the lines off the singular point end, and the singular line goes on

The line has finitely many strands. With this, one premise is left: the bound on the outer turns of a line from an
interior point (`OuterTurnsAll`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.PrintedIV IGBlueprint.PrintedIV.R4A

namespace IGBlueprint.R4AOff

/-- **Finitely many strands**: the continued line crosses no ring off the singular point infinitely often, if its
argument is bounded while it is in the outer disc of the ring. -/
theorem finiteStrands_holds (k α β θ : ℝ) (z u : ℂ) (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (hu : Complex.exp u ∈ points (around hWin z)) : FiniteStrands k α β θ z u b := by
  refine finiteStrands_of k α β θ z u hk hα hz b hb hu (passagesBounded_holds k α β θ z u hk hα hz b hb hu)
    (noSelfArc_holds k α β θ z u hk hα hz b hb hu) fun p hp => ?_
  exact IGBlueprint.PrintedIV.HalfDisc.halfDisc k α β θ z u hk hα hz b hb hu p hp

/-- **The end of the lines off the singular point**, from the bound on their outer turns. -/
theorem offLineEnds_of (hO : OuterTurnsAll) : OffLineEnds := by
  intro k α β θ z u hk hα hz b hb hu Ω _ P _ h _ hlaw
  have hs := finiteStrands_holds k α β θ z u hk hα hz b hb hu
  exact off_line_ends_of_strands k α β θ z u hk hα hz b hb hu P h hlaw hs
    (lineTurnsFinitely_of_outerTurns hO k α β θ z u hk hα hz b hb hu hs)

/-- **The singular line goes on**, from the same premise. -/
theorem goes_on_of (hO : OuterTurnsAll)
    (k α β x θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im) (b : Steps) (hb : b.valid) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (ξ : Ω → ℝ≥0 → ℂ) (T : Ω → ℝ≥0∞),
      Measurable h ∧ HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) ∧
      SingularLine k α β b x θ z P h η ζ ∧ GoesOn k α β b θ z P h η ζ ξ T ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ζ ω ≤ (t : ℝ≥0∞) → (t : ℝ≥0∞) < T ω → 0 < (ξ ω t).im) :=
  goes_on_of_offLineEnds (offLineEnds_of hO) k α β x θ z hk hα hz b hb

end IGBlueprint.R4AOff

#print axioms IGBlueprint.R4AOff.finiteStrands_holds
#print axioms IGBlueprint.R4AOff.offLineEnds_of
#print axioms IGBlueprint.R4AOff.goes_on_of
