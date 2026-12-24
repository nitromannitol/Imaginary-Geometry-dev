import IGBlueprint.Lib.N6_3Null
import IGBlueprint.S03Data

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint

/-- **The terminal germ of an adjacent chord** (unconditional), from the first clause of the
adjacent reversal (the statement of 3.2): the reversed adjacent chord is the reference with the
exchanged weights. -/
theorem term_adj {k a b : ℝ} (hrev : AdjacentReversal k a b) (G : Set Curve)
    (hG : Germ stubSeq G) :
    adjLaw k a b (Curve.rev ⁻¹' G) = inChart exchange (adjLaw k b a) G := by
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  rw [← hrev.1, backwards, Measure.map_apply N17_2Rev.continuous_rev.measurable hGm]

/-- **The terminal identification of an adjacent word**, from the statement of 3.2. -/
theorem termIdent_adj {k a b : ℝ} (hrev : AdjacentReversal k a b) :
    TermIdent k (Word.adjacent a b) := by
  intro G hG
  obtain ⟨hl, hr⟩ := total_adjacent a b
  rw [hl, hr]
  exact term_adj hrev G hG

end IGBlueprint.Lib.N6_3
