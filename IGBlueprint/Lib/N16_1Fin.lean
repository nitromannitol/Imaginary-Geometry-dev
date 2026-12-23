import IGBlueprint.Lib.N16_1FinChain
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N16_2

/-!
# Node 16.1: obstruction to deterministic finite reverse data

If one of the weights of an adjacent chord with `4 < K < 8` is below `K/2-4`, the reversed chord is not the
chord of any finite ordered word.

The small weight may be taken on the left (mirror).  Suppose that the reversed chord with the weights `b < K/2-4`
and `a` has a finite word.  Then the chord visits the negative axis in one order both ways, so that it has no
fold: it does not come back to `(-x,0)` after a visit of `-x` (`noFold_of_reverse`).  This passes to the critical
total weight `a = K-6-b` (`N16_1FinChain`), and there it contradicts the target invariance, the duality with the
left boundary, and the visits of the positive axis by a chord in the pocket of this boundary (`N16_1FinTop`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib

attribute [-instance] curveTopology

theorem changeEnds_mirror (c : Curve) : changeEnds (c.map mirror) = (changeEnds c).map mirror := by
  have hm : Continuous mirror := N3_2.continuous_mirror
  have he : Continuous exchange := mob_exchange.cont
  show ((c.map mirror).rev).map exchange = (c.rev.map exchange).map mirror
  rw [N3_2.rev_map isCompact_univ (subset_univ _) hm.continuousOn, N61_1.map_comp_curve hm he,
    N61_1.map_comp_curve he hm]
  congr 1
  exact funext fun x => N16_2.exchange_mirror x

theorem reverseLaw_mirror (μ : Measure Curve) :
    reverseLaw (inChart mirror μ) = inChart mirror (reverseLaw μ) := by
  have hm : Measurable fun c : Curve => c.map mirror := N61_1.measurable_cmap N3_2.continuous_mirror
  show (μ.map fun c => c.map mirror).map changeEnds = (μ.map changeEnds).map fun c => c.map mirror
  rw [Measure.map_map measurable_changeEnds hm, Measure.map_map hm measurable_changeEnds]
  congr 1
  exact funext changeEnds_mirror

theorem chordal_mirror {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) :
    inChart mirror (chordal K w) = chordal K w.swap := by
  rw [N15_3.chordal_swap hK hw, ← N1_1.map_eq_cmap' N1_1.iso_mirror]
  rfl

/-- **Node 16.1.** The reversed adjacent chord with a weight below `K/2-4` is not the chord of any finite
ordered word. -/
theorem n16_1 (K a b : ℝ) (hK : narrow K) (ha : -2 < a) (hb : -2 < b)
    (h : min a b < crit K) :
    ∀ w : Word, w.ordered → reverseLaw (adjLaw K a b) ≠ chordal K w := by
  intro w hw
  rcases min_lt_iff.1 h with h1 | h1
  · exact reverse_left hK ha h1 hb hw
  · intro he
    have hK0 : 0 < K := by linarith [hK.1]
    refine reverse_left hK hb h1 ha (N15_3.ordered_swap hw) ?_
    rw [← N3_2.adj_mirror K b a hK0, reverseLaw_mirror, he, chordal_mirror hK0 hw]

end IGBlueprint.Lib.N16_1Fin
