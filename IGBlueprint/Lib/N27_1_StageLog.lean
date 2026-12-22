import IGBlueprint.Lib.N27_1_ProperStage
import IGBlueprint.Lib.N29_1B

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N29_1

theorem StageLog {W U : Window} {r : PlaneRay} (hw : exitWindow W U) (hr : logStage W r) :
    let J := Iic (r.exitTime W)
    ContinuousOn r.tipLog J ∧ InjOn r.tipLog J ∧
    (∀ t ∈ J, Complex.exp (r.tipLog t) = r.η t) ∧
    Tendsto (Complex.re ∘ r.tipLog) atBot atBot := by
  intro J
  obtain ⟨a, j, ha, hc, rfl⟩ := hr
  have hb : Bornology.IsBounded (points W) := hw.2.2.1.isBounded.subset subset_closure
  set e := a.addIndex j with he
  have hTip : TipProps e := tipProps_addIndex ha.toTipProps j
  set T := e.exitTime W with hT
  have hex : (e.exitRay W).exitTime W = T := exitTime_absolute hTip hw.1 hb
  have hJ : J = Iic T := by
    show Iic ((e.exitRay W).exitTime W) = Iic T
    rw [hex]
  have hlog : ∀ t ≤ T, (e.exitRay W).tipLog t = deck j (a.tipLog t) := by
    intro t ht
    show (e.absolute T).tipLog t = _
    rw [tipLog_absolute ht, he, tipLog_addIndex]
  have hη : ∀ t ≤ T, (e.exitRay W).η t = a.η t := by
    intro t ht
    show a.η (min T t) = a.η t
    rw [min_eq_right ht]
  have hdeck : Continuous (deck j) := by
    unfold deck
    fun_prop
  rw [hJ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hdeck.comp hc).continuousOn.congr fun t ht => hlog t ht
  · intro s hs t ht hst
    rw [hlog s hs, hlog t ht] at hst
    apply injective_tipLog ha hc
    unfold deck at hst
    exact add_right_cancel hst
  · intro t ht
    rw [hlog t ht, hη t ht, ← exp_tipLog (ha.tip t) (ha.ne t), Complex.exp_eq_exp_iff_exists_int]
    refine ⟨j, ?_⟩
    simp only [deck, fullTurn]
    push_cast
    ring
  · have h : (Complex.re ∘ a.tipLog) =ᶠ[atBot] (Complex.re ∘ (e.exitRay W).tipLog) := by
      filter_upwards [eventually_le_atBot T] with t ht
      simp only [Function.comp, hlog t ht, re_deck]
    exact (tendsto_re_tipLog_atBot ha).congr' h

end IGBlueprint.Lib.N27_1
