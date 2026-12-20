import IGBlueprint.Lib.N29_2ExteriorCorrection
import IGBlueprint.Lib.N24_5ScaleCore
import IGBlueprint.Lib.RadialLog

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint IGBlueprint.Lib N21_3 N29_2

/-- The normalized exterior log terms are unchanged by changing the capacity origin. -/
theorem exterior_logs_viewedAt {e : PlaneRay} (he : e.generated) (s c : ℝ) :
    EqOn (extQ (e.viewedAt c) s) (extQ e (s+c)) D ∧
    EqOn (extL (e.viewedAt c) s) (extL e (s+c)) D := by
  let e' := e.viewedAt c
  let R := recipChart (e.inv (s+c))
  let R' := recipChart (e'.inv s)
  have h0 := (N24_5Ray.atTip_of_generated he (s+c)).1
  have h1 := (N24_5Scale.atTip_viewedAt c he s).1
  have hscale : (Real.exp (-c) : ℂ)⁻¹ = (Real.exp c : ℂ) := by
    rw [← Complex.ofReal_inv,Real.exp_neg,inv_inv]
  have heq : EqOn R' (fun z => (Real.exp c : ℂ)*R z) D := by
    intro z hz
    by_cases hn : z = 0
    · subst z
      change recipChart (e'.inv s) 0 = (Real.exp c : ℂ)*recipChart (e.inv (s+c)) 0
      rw [recipChart_zero h1,recipChart_zero h0,mul_zero]
    have hw : z ∈ puncDisc := ⟨hz,hn⟩
    change recipChart (e'.inv s) z = (Real.exp c : ℂ)*recipChart (e.inv (s+c)) z
    rw [recipChart_eq h1 hw,recipChart_eq h0 hw]
    have hchart : N21_3.chart (e'.inv s) z = (Real.exp (-c) : ℂ)*N21_3.chart (e.inv (s+c)) z := by
      unfold N21_3.chart
      rw [show e'.inv s = dilation (Real.exp (-c)) ∘ e.inv (s+c) from N24_5Scale.inv_viewedAt c he s,
        Function.comp_apply,N24_5Scale.value_dilation]
    rw [hchart,mul_inv_rev,hscale,mul_comm]
  have hderiv (z : ℂ) (hz : z ∈ D) : deriv R' z = (Real.exp c : ℂ)*deriv R z := by
    have hR := differentiableOn_recipChart h0 (zero_mem_trace e _)
    have hd := ((hR.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul (Real.exp c : ℂ))
    exact (hd.congr_of_eventuallyEq (eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => heq hw)).deriv
  have hQ (z : ℂ) (hz : z ∈ D) : denQ e' s z = denQ e (s+c) z := by
    by_cases hne : z = 0
    · subst z; rw [(denQ_props h1).2.2,(denQ_props h0).2.2]
    unfold denQ
    rw [dslope_of_ne _ hne,dslope_of_ne _ hne,slope_def_field,slope_def_field,recipChart_zero h1,recipChart_zero h0]
    simp only [sub_zero]
    change (Real.exp s : ℂ)*(R' z/z) = (Real.exp (s+c) : ℂ)*(R z/z)
    rw [heq hz,Real.exp_add,Complex.ofReal_mul]
    ring
  have hL (z : ℂ) (hz : z ∈ D) : denL e' s z = denL e (s+c) z := by
    change (Real.exp s : ℂ)*deriv R' z = (Real.exp (s+c) : ℂ)*deriv R z
    rw [hderiv z hz,Real.exp_add,Complex.ofReal_mul]
    ring
  have hQexp (z : ℂ) (hz : z ∈ D) : Complex.exp (extQ e' s z) = Complex.exp (extQ e (s+c) z) := by
    rw [exp_extQ_eq h1 hz,exp_extQ_eq h0 hz,hQ z hz]
  have hLexp (z : ℂ) (hz : z ∈ D) : Complex.exp (extL e' s z) = Complex.exp (extL e (s+c) z) := by
    rw [exp_extL_eq h1 hz,exp_extL_eq h0 hz,hL z hz]
  exact ⟨eq_of_exp_eq_on_D
    (differentiableOn_extDisc h1 (extLog_Q_spec h1).1 (extLog_Q_spec h1).2.1).continuousOn
    (differentiableOn_extDisc h0 (extLog_Q_spec h0).1 (extLog_Q_spec h0).2.1).continuousOn
    hQexp (by simp [extQ,extDisc_zero]),eq_of_exp_eq_on_D
    (differentiableOn_extDisc h1 (extLog_L_spec h1).1 (extLog_L_spec h1).2.1).continuousOn
    (differentiableOn_extDisc h0 (extLog_L_spec h0).1 (extLog_L_spec h0).2.1).continuousOn
    hLexp (by simp [extL,extDisc_zero])⟩

/-- The regular chart corrections differ by exactly the real logarithmic insertion
constant in the capacity-shifted field. -/
theorem chartTerm_viewedAt {e : PlaneRay} (he : e.generated) (p : Seed) (s c : ℝ)
    {z : ℂ} (hz : z ∈ (puncDisc : Set ℂ)) :
    (e.viewedAt c).chartTerm p s (localCoord ((e.viewedAt c).inv s) z) =
      e.chartTerm p (s+c) (localCoord (e.inv (s+c)) z)-p.b*c := by
  have ⟨hq,hl⟩ := exterior_logs_viewedAt he s c
  have hq' (u : PlaneRay) (t : ℝ) : extQ u t z =
      u.extLog t (fun x => x*u.jCoord t x/Real.exp t) (localCoord (u.inv t) z) :=
    extDisc_of_ne _ hz.2
  have hl' (u : PlaneRay) (t : ℝ) : extL u t z =
      u.extLog t (fun x => -x^2*deriv (u.jCoord t) x/Real.exp t) (localCoord (u.inv t) z) :=
    extDisc_of_ne _ hz.2
  simp only [PlaneRay.chartTerm]
  rw [← hq',← hl',← hq',← hl']
  rw [hq hz.1,hl hz.1]
  ring

end IGBlueprint.Lib.N29_1
