import IGBlueprint.Lib.N29_2AnalyticReadCore
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N29_2ExteriorReadCore
import IGBlueprint.Lib.N21_3CenterChart

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N21_3

theorem exp_extQ_eq {e : PlaneRay} {s : ℝ} {w : ℂ}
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

theorem exp_extL_eq {e : PlaneRay} {s : ℝ} {w : ℂ}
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
theorem exists_measurable_exteriorCorrection_from_compact_trace (p : Seed) (s : ℝ) :
    ∃ F : (ℝ → ℂ) → ℂ → ℂ, ∃ G : (ℝ → ℂ) → ℂ → ℝ, Measurable F ∧ Measurable G ∧
      (∀ η η' : ℝ → ℂ, EqOn η η' (Iic s) → F η = F η' ∧ G η = G η') ∧
      ∀ e : PlaneRay, GoodRay e → reciprocalDisk (e.trace s) s (e.inv s) →
        EqOn (F e.η) (localCoord (e.inv s)) (points punctured) ∧
        EqOn (G e.η) (fun w => -e.chartTerm p s (localCoord (e.inv s) w)) (points punctured) := by
  obtain ⟨R, hR, hcausal, hr⟩ := exists_measurable_recip_from_compact_trace s
  let Q := fun (η : ℝ → ℂ) (w : ℂ) => (if w = 0 then 1 else (Real.exp s : ℂ)*(R η w / w))⁻¹
  let L := fun (η : ℝ → ℂ) (w : ℂ) => ((Real.exp s : ℂ)*derivativeRead (R η) w)⁻¹
  let q := fun (η : ℝ → ℂ) (w : ℂ) => normalizedLogRead (Q η) w
  let l := fun (η : ℝ → ℂ) (w : ℂ) => normalizedLogRead (L η) w
  have hQm : Measurable Q := Measurable.of_eval fun w => by
    by_cases hw : w = 0
    · simp only [Q, if_pos hw, inv_one]
      exact measurable_const
    · simp only [Q, if_neg hw]
      exact ((((measurable_pi_apply w).comp hR).div_const w).const_mul (Real.exp s : ℂ)).inv
  have hLm : Measurable L := Measurable.of_eval fun w => (((measurable_derivativeRead w).comp hR).const_mul (Real.exp s : ℂ)).inv
  have hqm (w : ℂ) : Measurable fun η => q η w := (measurable_normalizedLogRead w).comp hQm
  have hlm (w : ℂ) : Measurable fun η => l η w := (measurable_normalizedLogRead w).comp hLm
  let c := fun (η : ℝ → ℂ) (w : ℂ) =>
    -(p.a * (q η w).im - p.σ * (l η w).im + p.b * (q η w).re + p.b * s - Real.pi * p.σ)
  refine ⟨fun η w => (R η w)⁻¹, c, Measurable.of_eval (fun w => ((measurable_pi_apply w).comp hR).inv),
    Measurable.of_eval (fun w => ?_), ?_, ?_⟩
  · unfold c
    exact (((((Complex.continuous_im.measurable.comp (hqm w)).const_mul p.a).sub
      ((Complex.continuous_im.measurable.comp (hlm w)).const_mul p.σ)).add
      ((Complex.continuous_re.measurable.comp (hqm w)).const_mul p.b)).add_const (p.b * s)).sub_const
        (Real.pi * p.σ) |>.neg
  · intro η η' heq
    have h := hcausal η η' heq
    exact ⟨by simp only [h],by simp only [c,q,l,Q,L,h]⟩
  · intro e hgood hf
    have hh : EqOn (R e.η) (recipChart (e.inv s)) D := hr e hgood hf
    have hQ : EqOn (Q e.η) (fun w => (denQ e s w)⁻¹) D := by
      intro w hw
      by_cases hz : w = 0
      · subst w
        simp [Q, (denQ_props hf).2.2]
      · have h0 := recipChart_zero hf
        simp only [Q, if_neg hz, denQ,
          hh hw, dslope_of_ne _ hz, slope_def_field, h0, sub_zero]
    have hL : EqOn (L e.η) (fun w => (denL e s w)⁻¹) D := by
      intro w hw
      have hd := differentiableOn_recipChart hf (zero_mem_trace e s)
      have hd' := (hd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have heq : R e.η =ᶠ[𝓝 w] recipChart (e.inv s) :=
        eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) (fun z hz => hh hz)
      have hDr := hd'.congr_of_eventuallyEq heq
      simp only [L, denL, derivativeRead_eq hDr.differentiableAt,
        hDr.deriv]
    have hq (w : ℂ) (hw : w ∈ D) : q e.η w = extQ e s w :=
      normalizedLogRead_eq hw ((differentiableOn_extDisc hf (extLog_Q_spec hf).1
        (extLog_Q_spec hf).2.1).continuousOn) (extDisc_zero _)
        (fun z hz => (exp_extQ_eq hf hz).trans (hQ hz).symm)
    have hl (w : ℂ) (hw : w ∈ D) : l e.η w = extL e s w :=
      normalizedLogRead_eq hw ((differentiableOn_extDisc hf (extLog_L_spec hf).1
        (extLog_L_spec hf).2.1).continuousOn) (extDisc_zero _)
        (fun z hz => (exp_extL_eq hf hz).trans (hL hz).symm)
    constructor
    · intro w hw
      rw [PlaneTurn.points_punctured] at hw
      change (R e.η w)⁻¹ = chart (e.inv s) w
      rw [hh hw.1, recipChart_eq hf hw, inv_inv]
    · intro w hw
      rw [PlaneTurn.points_punctured] at hw
      change -(p.a * (q e.η w).im - p.σ * (l e.η w).im + p.b * (q e.η w).re + p.b * s - Real.pi * p.σ) =
        -e.chartTerm p s (chart (e.inv s) w)
      rw [hq w hw.1, hl w hw.1]
      simp only [PlaneRay.chartTerm, extQ, extL, extDisc_of_ne _ hw.2]

theorem exists_measurable_exteriorCorrection_from_trace (p : Seed) (s : ℝ) :
    ∃ F : (ℝ → ℂ) → ℂ → ℂ, ∃ G : (ℝ → ℂ) → ℂ → ℝ, Measurable F ∧ Measurable G ∧
      (∀ η η' : ℝ → ℂ, EqOn η η' (Iic s) → F η = F η' ∧ G η = G η') ∧
      ∀ e : PlaneRay, e.generated →
        EqOn (F e.η) (localCoord (e.inv s)) (points punctured) ∧
        EqOn (G e.η) (fun w => -e.chartTerm p s (localCoord (e.inv s) w)) (points punctured) := by
  obtain ⟨F,G,hF,hG,hcausal,h⟩ := exists_measurable_exteriorCorrection_from_compact_trace p s
  exact ⟨F,G,hF,hG,hcausal,fun e he=>h e
    ⟨N24_5Ray.continuous_eta he,(he s).1⟩ (N24_5Ray.atTip_of_generated he s).1⟩

/-- Borel versions of both the exterior chart and the regular field correction in the punctured
unit disk. They agree with the frozen charts for every generated ray. -/
theorem exists_measurable_exteriorChartCorrection (p : Seed) :
    ∃ F : PlaneRay → ℂ → ℂ, ∃ G : PlaneRay → ℂ → ℝ, Measurable F ∧ Measurable G ∧
      ∀ e : PlaneRay, e.generated →
        EqOn (F e) (localCoord (e.inv 0)) (points punctured) ∧
        EqOn (G e) (fun w => -e.chartTerm p 0 (localCoord (e.inv 0) w)) (points punctured) := by
  obtain ⟨F,G,hF,hG,-,h⟩ := exists_measurable_exteriorCorrection_from_trace p 0
  exact ⟨fun e => F e.η,fun e => G e.η,hF.comp N20_0.measurable_planeη,
    hG.comp N20_0.measurable_planeη,h⟩

end IGBlueprint.Lib.N29_2
