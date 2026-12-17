import IGBlueprint.Lib.N29_2AnalyticRead
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N29_2ExteriorRead
import IGBlueprint.Lib.N21_3CenterChart

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N21_3

private theorem exp_extQ_eq {e : PlaneRay} {s : ℝ} {w : ℂ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) (hw : w ∈ D) :
    Complex.exp (extQ e s w) = (denQ e s w)⁻¹ := by
  by_cases hz : w = 0
  · subst w
    rw [extQ, extDisc_zero, Complex.exp_zero, (denQ_props hf).2.2, inv_one]
  let hw' : w ∈ (puncDisc : Set ℂ) := ⟨hw, hz⟩
  have hx := (isConformalBijection_chart hf).2.mapsTo hw'
  have hne := recipChart_ne_zero hf (zero_mem_trace e s) hw'
  have hexp : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  have hx' : chart (e.inv s) w = (recipChart (e.inv s) w)⁻¹ := by
    rw [recipChart_eq hf hw', inv_inv]
  rw [extQ, extDisc_of_ne _ hz, (extLog_Q_spec hf).2.2 _ hx, jCoord_chart hf hw', hx',
    denQ, dslope_of_ne _ hz, slope_def_field, recipChart_zero hf, sub_zero, sub_zero]
  field_simp [hz, hne, hexp]

private theorem exp_extL_eq {e : PlaneRay} {s : ℝ} {w : ℂ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) (hw : w ∈ D) :
    Complex.exp (extL e s w) = (denL e s w)⁻¹ := by
  by_cases hz : w = 0
  · subst w
    rw [extL, extDisc_zero, Complex.exp_zero, (denL_props hf).2.2, inv_one]
  let hw' : w ∈ (puncDisc : Set ℂ) := ⟨hw, hz⟩
  have hx := (isConformalBijection_chart hf).2.mapsTo hw'
  have h0 := zero_mem_trace e s
  have hne := recipChart_ne_zero hf h0 hw'
  have hexp : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  have hd := differentiableOn_recipChart hf h0
  have hder := (hd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have hdne := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd (injOn_recipChart hf h0) hw
  have hx' : chart (e.inv s) w = (recipChart (e.inv s) w)⁻¹ := by
    rw [recipChart_eq hf hw', inv_inv]
  have he : chart (e.inv s) =ᶠ[𝓝 w] fun v => (recipChart (e.inv s) v)⁻¹ :=
    eventuallyEq_of_mem (isOpen_puncDisc.mem_nhds hw') fun v hv => by rw [recipChart_eq hf hv, inv_inv]
  have hFd := ((hder.inv hne).congr_of_eventuallyEq he).deriv
  rw [extL, extDisc_of_ne _ hz, (extLog_L_spec hf).2.2 _ hx, (hasDerivAt_jCoord hf hx).deriv,
    jCoord_chart hf hw', hFd, hx', denL]
  field_simp [hne, hexp, hdne]

/-- Borel versions of both the exterior chart and the regular field correction in the punctured
unit disk. They agree with the frozen charts for every generated ray. -/
theorem exists_measurable_exteriorChartCorrection (p : Seed) :
    ∃ F : PlaneRay → ℂ → ℂ, ∃ G : PlaneRay → ℂ → ℝ, Measurable F ∧ Measurable G ∧
      ∀ e, e.generated →
        EqOn (F e) (localCoord (e.inv 0)) (points punctured) ∧
        EqOn (G e) (fun w => -e.chartTerm p 0 (localCoord (e.inv 0) w)) (points punctured) := by
  obtain ⟨R, hR, hr⟩ := exists_measurable_recip_atCut 0
  let Q := fun (e : PlaneRay) (w : ℂ) => (if w = 0 then 1 else R e w / w)⁻¹
  let L := fun (e : PlaneRay) (w : ℂ) => (derivativeRead (R e) w)⁻¹
  let q := fun (e : PlaneRay) (w : ℂ) => normalizedLogRead (Q e) w
  let l := fun (e : PlaneRay) (w : ℂ) => normalizedLogRead (L e) w
  have hQm : Measurable Q := Measurable.of_eval fun w => by
    by_cases hw : w = 0
    · simp only [Q, if_pos hw, inv_one]
      exact measurable_const
    · simp only [Q, if_neg hw]
      exact (((measurable_pi_apply w).comp hR).div_const w).inv
  have hLm : Measurable L := Measurable.of_eval fun w => ((measurable_derivativeRead w).comp hR).inv
  have hqm (w : ℂ) : Measurable fun e => q e w := (measurable_normalizedLogRead w).comp hQm
  have hlm (w : ℂ) : Measurable fun e => l e w := (measurable_normalizedLogRead w).comp hLm
  let c := fun (e : PlaneRay) (w : ℂ) =>
    -(p.a * (q e w).im - p.σ * (l e w).im + p.b * (q e w).re + p.b * 0 - Real.pi * p.σ)
  refine ⟨fun e w => (R e w)⁻¹, c, Measurable.of_eval (fun w => ((measurable_pi_apply w).comp hR).inv),
    Measurable.of_eval (fun w => ?_), ?_⟩
  · unfold c
    exact (((((Complex.continuous_im.measurable.comp (hqm w)).const_mul p.a).sub
      ((Complex.continuous_im.measurable.comp (hlm w)).const_mul p.σ)).add
      ((Complex.continuous_re.measurable.comp (hqm w)).const_mul p.b)).add_const (p.b * 0)).sub_const
        (Real.pi * p.σ) |>.neg
  · intro e he
    have hf := (N24_5Ray.atTip_of_generated he 0).1
    have hh : EqOn (R e) (recipChart (e.inv 0)) D := hr e he
    have hQ : EqOn (Q e) (fun w => (denQ e 0 w)⁻¹) D := by
      intro w hw
      by_cases hz : w = 0
      · subst w
        simp [Q, (denQ_props hf).2.2]
      · have h0 := recipChart_zero hf
        simp only [Q, if_neg hz, denQ, Real.exp_zero, Complex.ofReal_one, one_mul,
          hh hw, dslope_of_ne _ hz, slope_def_field, h0, sub_zero]
    have hL : EqOn (L e) (fun w => (denL e 0 w)⁻¹) D := by
      intro w hw
      have hd := differentiableOn_recipChart hf (zero_mem_trace e 0)
      have hd' := (hd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have heq : R e =ᶠ[𝓝 w] recipChart (e.inv 0) :=
        eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) (fun z hz => hh hz)
      have hDr := hd'.congr_of_eventuallyEq heq
      simp only [L, denL, Real.exp_zero, Complex.ofReal_one, one_mul, derivativeRead_eq hDr.differentiableAt,
        hDr.deriv]
    have hq (w : ℂ) (hw : w ∈ D) : q e w = extQ e 0 w :=
      normalizedLogRead_eq hw ((differentiableOn_extDisc hf (extLog_Q_spec hf).1
        (extLog_Q_spec hf).2.1).continuousOn) (extDisc_zero _)
        (fun z hz => (exp_extQ_eq hf hz).trans (hQ hz).symm)
    have hl (w : ℂ) (hw : w ∈ D) : l e w = extL e 0 w :=
      normalizedLogRead_eq hw ((differentiableOn_extDisc hf (extLog_L_spec hf).1
        (extLog_L_spec hf).2.1).continuousOn) (extDisc_zero _)
        (fun z hz => (exp_extL_eq hf hz).trans (hL hz).symm)
    constructor
    · intro w hw
      rw [PlaneTurn.points_punctured] at hw
      change (R e w)⁻¹ = chart (e.inv 0) w
      rw [hh hw.1, recipChart_eq hf hw, inv_inv]
    · intro w hw
      rw [PlaneTurn.points_punctured] at hw
      change -(p.a * (q e w).im - p.σ * (l e w).im + p.b * (q e w).re + p.b * 0 - Real.pi * p.σ) =
        -e.chartTerm p 0 (chart (e.inv 0) w)
      rw [hq w hw.1, hl w hw.1]
      simp only [PlaneRay.chartTerm, extQ, extL, extDisc_of_ne _ hw.2]

end IGBlueprint.Lib.N29_2
