import IGBlueprint.Lib.N29_2ExteriorCorrection

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory Metric Set Topology
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N25_6
open IGBlueprint N21_3 N29_2

/-! Compact-record forms of the exterior chart readers of Lib.N29_2, kept
separate so that the shared Node 29.2 files stay unchanged. -/

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

theorem exists_measurable_recip_from_compact_trace (s : ℝ) :
    ∃ F : (ℝ → ℂ) → ℂ → ℂ, Measurable F ∧
      (∀ η η' : ℝ → ℂ, EqOn η η' (Iic s) → F η = F η') ∧
      ∀ e : PlaneRay, N21_3.GoodRay e → reciprocalDisk (e.trace s) s (e.inv s) → ∀ z ∈ D, F e.η z = N21_3.recipChart (e.inv s) z := by
  let grid (η : ℝ → ℂ) (n : ℕ) := N21_3.finNC fun i : Fin (n+1) => η (N21_3.tq s i)
  let hull (η : ℝ → ℂ) : NonemptyCompacts ℂ := limUnder atTop (grid η)
  have hgrid (n : ℕ) : Measurable fun η : ℝ → ℂ => grid η n :=
    (N21_3.continuous_finNC _).measurable.comp
      (measurable_pi_iff.2 fun i => measurable_pi_apply (N21_3.tq s i))
  have hHullMeas : Measurable hull :=
    (StronglyMeasurable.limUnder fun n => (hgrid n).stronglyMeasurable).measurable
  have hHull {e : PlaneRay} (hgood : N21_3.GoodRay e) : (hull e.η : Set ℂ) = e.trace s := by
    have hclosed := N21_3.isClosed_trace e s hgood.2 hgood.1.continuousOn
    rw [show hull e.η = N21_3.hullNC e s from (N21_3.tendsto_gridNC hgood s).limUnder_eq,
      N21_3.coe_hullNC hgood s, hclosed.closure_eq]
  have hex (z : ℂ) : ∃ ψ : NonemptyCompacts ℂ → ℂ, Measurable ψ ∧
      ∀ K ∈ N21_3.chartSet s, z ∈ D → ψ K = N21_3.chartFn s z K := by
    by_cases hz : z ∈ D
    · obtain ⟨ψ, hm, he⟩ := N21_3.exists_measurable_chartFn s hz
      exact ⟨ψ, hm, fun K hK _ => he K hK⟩
    · exact ⟨fun _ => 0, measurable_const, fun _ _ h => (hz h).elim⟩
  choose ψ hm he using hex
  refine ⟨fun η z => ψ z (hull η), Measurable.of_eval (fun z => (hm z).comp hHullMeas), ?_, ?_⟩
  · intro η η' heq
    have hg : grid η = grid η' := by
      funext n
      apply congrArg N21_3.finNC
      funext i
      exact heq (N21_3.tq_le s i)
    have hh : hull η = hull η' := congrArg (fun g => limUnder atTop g) hg
    simp only [hh]
  · intro e hgood hrec z hz
    have hmem : hull e.η ∈ N21_3.chartSet s := by
      change (0 : ℂ) ∈ (hull e.η : Set ℂ) ∧ reciprocalDisk (hull e.η : Set ℂ) s (exteriorInverse (hull e.η : Set ℂ) s)
      rw [hHull hgood]
      exact ⟨N24_5Ray.zero_mem_trace e s, hrec⟩
    change ψ z (hull e.η) = _
    rw [he z (hull e.η) hmem hz, N21_3.chartFn, hHull hgood]
    rfl

/-- Borel versions of both the exterior chart and the regular field correction in the punctured
unit disk. They agree with the frozen charts for every generated ray. -/
theorem exists_measurable_exteriorCorrection_from_compact_trace (p : Seed) (s : ℝ) :
    ∃ F : (ℝ → ℂ) → ℂ → ℂ, ∃ G : (ℝ → ℂ) → ℂ → ℝ, Measurable F ∧ Measurable G ∧
      (∀ η η' : ℝ → ℂ, EqOn η η' (Iic s) → F η = F η' ∧ G η = G η') ∧
      ∀ e : PlaneRay, GoodRay e → reciprocalDisk (e.trace s) s (e.inv s) →
        EqOn (F e.η) (localCoord (e.inv s)) (points punctured) ∧
        EqOn (G e.η) (fun w => -e.chartTerm p s (localCoord (e.inv s) w)) (points punctured) := by
  obtain ⟨R, hR, hcausal, hr⟩ := IGBlueprint.Lib.N25_6.exists_measurable_recip_from_compact_trace s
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

end IGBlueprint.Lib.N25_6
