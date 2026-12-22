import IGBlueprint.Lib.N21_3Coef
import IGBlueprint.Lib.N29_1V

/-! Node 27.1, card 172. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open N21_3

theorem ExtQDisk {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    EqOn (extQ e s) (logAt D (N29_1.diskB s (e.inv s)) 0 0) D := by
  obtain ⟨hd, h0, he⟩ := N29_1.logAt_diskB hf (zero_mem_trace e s)
  obtain ⟨hGd, hGt, hGe⟩ := extLog_Q_spec hf
  have hQd : DifferentiableOn ℂ (extQ e s) D := differentiableOn_extDisc hf hGd hGt
  have hQ0 : extQ e s 0 = 0 := extDisc_zero _
  have hexp : ∀ w ∈ D, Complex.exp (extQ e s w) = N29_1.diskB s (e.inv s) w := by
    intro w hw
    by_cases h : w = 0
    · subst h
      rw [hQ0, Complex.exp_zero]
      simp [N29_1.diskB]
    · have hw' : w ∈ (puncDisc : Set ℂ) := ⟨hw, h⟩
      unfold extQ
      rw [extDisc_of_ne _ h, hGe _ (chart_mem_exterior hf hw'), jCoord_chart hf hw']
      have hch : chart (e.inv s) w = localCoord (e.inv s) w := rfl
      rw [hch, N29_1.diskB, if_neg h, Real.exp_neg, Complex.ofReal_inv]
      ring
  have hc1 := continuousOn_iff_continuous_restrict.1 hQd.continuousOn
  have hc2 := continuousOn_iff_continuous_restrict.1 hd.continuousOn
  haveI : PreconnectedSpace D :=
    Subtype.preconnectedSpace (convex_ball (0 : ℂ) 1).isPreconnected
  have h := Complex.isCoveringMap_exp.eq_of_comp_eq hc1 hc2
    (funext fun w => Subtype.ext ((hexp w w.2).trans (he w w.2).symm))
    ⟨0, mem_ball_self one_pos⟩ (hQ0.trans h0.symm)
  exact fun w hw => congrFun h ⟨w, hw⟩

end IGBlueprint.Lib.N27_1
