import IGBlueprint.Lib.N14_2Conjugate
import IGBlueprint.S03Data

/-! Pushforward of a chord in its physical chart. The right-hand chart
is continuous only on the closed half-plane, so the measure composition
uses the almost-sure trace inclusion. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N3_2

theorem chart_post {P : Measure Curve} (ht : ∀ᵐ c ∂P, c.trace ⊆ closure half)
    {f g : SphereMap} (hf : ContinuousOn f (closure half)) (hg : Continuous g) :
    inChart g (inChart f P) = inChart (g ∘ f) P := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hfm := N17_2Chart.aemeasurable_map hK hf ht
  have hgm := (N17_2Chart.continuous_mapCurve hg).measurable
  unfold inChart
  rw [AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable hfm]
  apply Measure.map_congr
  filter_upwards [ht] with c hc
  exact N17_2Chart.map_map hK isCompact_univ hc hf (fun _ _ => mem_univ _) hg.continuousOn

theorem chart_star {k l r : ℝ} (hk : 0 < k) (ha : AdjacentReversal k l r)
    {f : SphereMap} (hf : ContinuousOn f (closure half)) :
    (inChart f (adjLaw k l r)).map starPath =
      inChart (antiExchange ∘ f ∘ antiExchange) (adjLaw k l r) := by
  have ht : ∀ᵐ c ∂adjLaw k l r, c.trace ⊆ closure half := ae_trace hk (ordered_adj l r)
  have ht' : ∀ᵐ c ∂(adjLaw k l r).map Curve.rev, c.trace ⊆ closure half := by
    apply (ae_map_iff N17_2Rev.continuous_rev.measurable.aemeasurable
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2
    exact ht.mono fun _ hc => trace_rev_subset isClosed_closure hc
  have hc := continuous_antiExchange.comp_continuousOn
    (hf.comp continuous_antiExchange.continuousOn mapsTo_antiExchange)
  have he : (antiExchange ∘ f ∘ antiExchange) ∘ antiExchange = antiExchange ∘ f := by
    funext z
    simp only [Function.comp_apply,anti_invol z]
  calc
    _ = inChart (antiExchange ∘ f) ((adjLaw k l r).map Curve.rev) := by
      rw [star_map,rev_inChart isClosed_closure ht hf,chart_post ht' hf continuous_antiExchange]
    _ = inChart (antiExchange ∘ f ∘ antiExchange)
        (inChart antiExchange ((adjLaw k l r).map Curve.rev)) := by
      rw [N17_2Comp.inChart_inChart ht' hc continuous_antiExchange.continuousOn
        mapsTo_antiExchange,he]
    _ = _ := congrArg (inChart (antiExchange ∘ f ∘ antiExchange)) ha.2.2

end IGBlueprint.Lib.N14_2
