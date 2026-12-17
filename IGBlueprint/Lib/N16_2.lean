import IGBlueprint.Lib.N3_2
import IGBlueprint.Derivatives

/-!
# Node 16.2: the anticonformal convention

The mirror commutes with the exchange `-1/z` (`exchange_mirror`), so the anticonformal reading of
a reversed adjacent chord is the reversal law of the mirrored chord, which is the adjacent chord with
the two weights exchanged (`antiExchange_eq`, via `N3_2.adj_mirror`). Hence the anticonformal clause
of 16.2 is 16.1 for the weights `(0, -3/2)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_2

open IGBlueprint

theorem exchange_mirror (x : Sph) : exchange (mirror x) = mirror (exchange x) := by
  induction x using OnePoint.rec with
  | infty =>
    show exchange (mirror pole) = mirror (exchange pole)
    rw [N1_1.mirror_pole, N6_3.exchange_pole, N1_1.mirror_pt]
    simp
  | coe z =>
    show exchange (mirror (pt z)) = mirror (exchange (pt z))
    rcases eq_or_ne z 0 with rfl | hz
    · rw [N1_1.mirror_pt]
      simp only [star_zero, neg_zero]
      rw [N6_3.exchange_zero, N1_1.mirror_pole]
    · have hz' : -(star z) ≠ 0 := neg_ne_zero.2 (star_ne_zero.2 hz)
      rw [N1_1.mirror_pt, N6_3.exchange_pt hz', N6_3.exchange_pt hz, N1_1.mirror_pt]
      congr 1
      simp [star_inv₀, inv_neg]

theorem exchange_comp_mirror : exchange ∘ mirror = antiExchange :=
  funext fun x => exchange_mirror x

/-- The reversal law is the exchange reading of the reversed law. -/
theorem reverseLaw_eq {Q : Measure Curve} (htr : ∀ᵐ c ∂Q, c.trace ⊆ closure half) :
    reverseLaw Q = inChart exchange (Q.map Curve.rev) := by
  have hrev : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have hT := (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
  have htr' : ∀ᵐ c ∂Q.map Curve.rev, c.trace ⊆ closure half := by
    refine (ae_map_iff hrev.aemeasurable hT).2 ?_
    filter_upwards [htr] with c hc
    exact N3_2.trace_rev_subset isClosed_closure hc
  unfold inChart reverseLaw
  rw [AEMeasurable.map_map_of_aemeasurable
    (N17_2Chart.aemeasurable_map isClosed_closure.isCompact
      N17_2Rev.continuous_exchange.continuousOn htr') hrev.aemeasurable]
  rfl

/-- **The anticonformal reading of a reversed adjacent chord.** -/
theorem antiExchange_eq {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    inChart antiExchange ((adjLaw k a b).map Curve.rev) = reverseLaw (adjLaw k b a) := by
  have htr := N3_2.ae_trace hk (N3_2.ordered_adj a b)
  have hrev : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  have hT := (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
  have htr' : ∀ᵐ c ∂(adjLaw k a b).map Curve.rev, c.trace ⊆ closure half := by
    refine (ae_map_iff hrev.aemeasurable hT).2 ?_
    filter_upwards [htr] with c hc
    exact N3_2.trace_rev_subset isClosed_closure hc
  calc inChart antiExchange ((adjLaw k a b).map Curve.rev)
        = inChart (exchange ∘ mirror) ((adjLaw k a b).map Curve.rev) := by
          rw [exchange_comp_mirror]
    _ = inChart exchange (inChart mirror ((adjLaw k a b).map Curve.rev)) :=
          (N17_2Comp.inChart_inChart htr' N17_2Rev.continuous_exchange.continuousOn
            N3_2.continuous_mirror.continuousOn N3_2.mapsTo_mirror).symm
    _ = inChart exchange ((inChart mirror (adjLaw k a b)).map Curve.rev) := by
          rw [N3_2.rev_inChart (P := adjLaw k a b) isClosed_closure htr
            N3_2.continuous_mirror.continuousOn]
    _ = inChart exchange ((adjLaw k b a).map Curve.rev) := by
          rw [N3_2.adj_mirror k b a hk]
    _ = reverseLaw (adjLaw k b a) :=
          (reverseLaw_eq (N3_2.ae_trace hk (N3_2.ordered_adj b a))).symm

end IGBlueprint.Lib.N16_2
