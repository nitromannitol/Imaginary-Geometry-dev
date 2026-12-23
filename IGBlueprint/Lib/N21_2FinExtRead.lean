import IGBlueprint.Lib.N21_3CenterChart
import IGBlueprint.Lib.N21_3Chart
import IGBlueprint.Lib.N21_3Meas
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N20_0PlaneMeas

/-! # Node 21.2: Borel readings of the exterior chart

The library proves these facts in files that import the statement of node 21.2. They are proved
again here so that they can be used for node 21.2 itself. The main result is
`exists_measurable_exteriorCorrection_from_trace`: the exterior chart at the time `s` and its field
correction are Borel functions of the trace before `s`. -/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N21_3
open TopologicalSpace (NonemptyCompacts)

theorem atTip_of_gen {e : PlaneRay} (he : e.generated) (s : ℝ) : e.atTip s :=
  ((he s).2.2.2 s le_rfl).2.1

theorem points_punctured : points punctured = (N21_3.puncDisc : Set ℂ) := by
  show interior (D \ {0}) = Metric.ball 0 1 \ {0}
  exact (Metric.isOpen_ball.sdiff isClosed_singleton).interior_eq

theorem argOf_exp_im_copy (z : ℂ) : ArgOf z.im (Complex.exp z) :=
  ⟨Complex.exp_ne_zero z, by
    rw [Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]⟩



/-- A single Borel readout of the complex derivative at a fixed point. -/
def derivativeRead (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  limUnder atTop fun n : ℕ => (n : ℂ) * (f (z + (n : ℂ)⁻¹) - f z)

theorem measurable_derivativeRead (z : ℂ) : Measurable fun f : ℂ → ℂ => derivativeRead f z := by
  have h (n : ℕ) : Measurable fun f : ℂ → ℂ => (n : ℂ) * (f (z + (n : ℂ)⁻¹) - f z) :=
    ((measurable_pi_apply (z + (n : ℂ)⁻¹)).sub (measurable_pi_apply z)).const_mul _
  exact (StronglyMeasurable.limUnder fun n => (h n).stronglyMeasurable).measurable

theorem derivativeRead_eq {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    derivativeRead f z = deriv f z := by
  have hn : Tendsto (fun n : ℕ => ‖(n : ℂ)‖) atTop atTop := by
    simpa only [Complex.norm_natCast] using (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [derivativeRead, smul_eq_mul] using (hf.hasDerivAt.hasFDerivAt.lim (1 : ℂ) hn).limUnder_eq

def segmentPoint (z : ℂ) (t : ℝ) : ℂ := max 0 (min t 1) • z

theorem segmentPoint_mem {z : ℂ} (hz : z ∈ D) (t : ℝ) : segmentPoint z t ∈ D := by
  refine mem_ball_zero_iff.2 ?_
  rw [segmentPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg z) (max_le (by norm_num) (min_le_right _ _))).trans_lt
    (mem_ball_zero_iff.1 hz)

/-- The logarithm based at zero, observed along the line segment inside the disk. -/
def normalizedLogRead (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.log ‖f z‖ : ℂ) + (N21_3.liftInc (fun t =>
    f (segmentPoint z t) / (‖f (segmentPoint z t)‖ : ℂ)) 0 1 : ℂ) * Complex.I

theorem measurable_normalizedLogRead (z : ℂ) : Measurable fun f : ℂ → ℂ => normalizedLogRead f z := by
  let P := fun (f : ℂ → ℂ) (t : ℝ) =>
    (f (segmentPoint z t) / (‖f (segmentPoint z t)‖ : ℂ), (0 : ℂ))
  have hP : Measurable P := Measurable.of_eval fun t => by
    have hm : Measurable fun f : ℂ → ℂ => f (segmentPoint z t) := measurable_pi_apply _
    exact (hm.div (Complex.continuous_ofReal.measurable.comp hm.norm)).prodMk measurable_const
  have hr := Real.measurable_log.comp ((measurable_pi_apply z : Measurable fun f : ℂ → ℂ => f z).norm)
  exact (Complex.continuous_ofReal.measurable.comp hr).add
    ((Complex.continuous_ofReal.measurable.comp ((N21_3.measurable_liftInc 0 1).comp hP)).mul_const _)

/-- The normalized logarithm readout remains Borel at a varying point of the disk. -/
theorem measurable_normalizedLogRead_of_family {Ω : Type} [MeasurableSpace Ω]
    {f : Ω → ℂ → ℂ} (hf : Measurable fun p : Ω × D => f p.1 p.2)
    {z : Ω → D} (hz : Measurable z) :
    Measurable fun ω => normalizedLogRead (f ω) (z ω) := by
  let P := fun (ω : Ω) (t : ℝ) => (f ω (segmentPoint (z ω) t) /
    (‖f ω (segmentPoint (z ω) t)‖ : ℂ), (0 : ℂ))
  have hP : Measurable P := Measurable.of_eval fun t => by
    have harg : Measurable fun ω => (⟨segmentPoint (z ω) t, segmentPoint_mem (z ω).2 t⟩ : D) :=
      ((measurable_subtype_coe.comp hz).const_smul (max 0 (min t 1))).subtype_mk
    have hm : Measurable fun ω => f ω (segmentPoint (z ω) t) :=
      hf.comp (measurable_id.prodMk harg)
    exact (hm.div (Complex.continuous_ofReal.measurable.comp hm.norm)).prodMk measurable_const
  have hr := Real.measurable_log.comp (hf.comp (measurable_id.prodMk hz)).norm
  exact (Complex.continuous_ofReal.measurable.comp hr).add
    ((Complex.continuous_ofReal.measurable.comp ((N21_3.measurable_liftInc 0 1).comp hP)).mul_const _)

theorem normalizedLogRead_eq {f L : ℂ → ℂ} {z : ℂ} (hz : z ∈ D)
    (hL : ContinuousOn L D) (h0 : L 0 = 0) (hexp : ∀ w ∈ D, Complex.exp (L w) = f w) :
    normalizedLogRead f z = L z := by
  have hc : Continuous (segmentPoint z) := ((continuous_const.max
    (continuous_id.min continuous_const)).smul continuous_const)
  have hD (t : ℝ) : segmentPoint z t ∈ D := segmentPoint_mem hz t
  let V := fun t => (L (segmentPoint z t)).im
  have hV : Continuous V := Complex.continuous_im.comp (hL.comp_continuous hc hD)
  have hphase : (fun t => f (segmentPoint z t) / (‖f (segmentPoint z t)‖ : ℂ)) = fun t => cis (V t) := by
    funext t
    let w := segmentPoint z t
    have he : Complex.exp (L w) = f w := hexp w (hD t)
    have hn : ‖f w‖ = Real.exp (L w).re := by rw [← he, Complex.norm_exp]
    have ha := argOf_exp_im_copy (L w)
    rw [he] at ha
    change f w / (‖f w‖ : ℂ) = cis (L w).im
    have H : (‖f w‖ : ℂ) ≠ 0 := by rw [hn]; exact_mod_cast (Real.exp_ne_zero _)
    calc
      f w / (‖f w‖ : ℂ) = ((‖f w‖ : ℂ) * cis (L w).im) / (‖f w‖ : ℂ) :=
        congrArg (fun a => a / (‖f w‖ : ℂ)) ha.2
      _ = cis (L w).im := by rw [mul_comm, mul_div_cancel_right₀ _ H]
  have h1 : V (0 + 1) = (L z).im := by norm_num [V, segmentPoint]
  have h2 : V 0 = 0 := by simp [V, segmentPoint, h0]
  have hre : Real.log ‖f z‖ = (L z).re := by rw [← hexp z hz, Complex.norm_exp, Real.log_exp]
  rw [normalizedLogRead, hphase, N21_3.liftInc_eq hV 0 (by norm_num : 0 ≤ (1 : ℝ)), h1, h2, sub_zero,
    hre, Complex.re_add_im]



attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The reciprocal exterior chart at a fixed capacity cut has a Borel readout on generated
geometry. The compact hull is decoded directly from the rational tip observations. -/
theorem exists_measurable_recip_from_trace (s : ℝ) :
    ∃ F : (ℝ → ℂ) → ℂ → ℂ, Measurable F ∧
      (∀ η η' : ℝ → ℂ, EqOn η η' (Iic s) → F η = F η') ∧
      ∀ e : PlaneRay, e.generated → ∀ z ∈ D, F e.η z = N21_3.recipChart (e.inv s) z := by
  let grid (η : ℝ → ℂ) (n : ℕ) := N21_3.finNC fun i : Fin (n+1) => η (N21_3.tq s i)
  let hull (η : ℝ → ℂ) : NonemptyCompacts ℂ := limUnder atTop (grid η)
  have hgrid (n : ℕ) : Measurable fun η : ℝ → ℂ => grid η n :=
    (N21_3.continuous_finNC _).measurable.comp
      (measurable_pi_iff.2 fun i => measurable_pi_apply (N21_3.tq s i))
  have hHullMeas : Measurable hull :=
    (StronglyMeasurable.limUnder fun n => (hgrid n).stronglyMeasurable).measurable
  have hHull {e : PlaneRay} (he : e.generated) : (hull e.η : Set ℂ) = e.trace s := by
    have hgood : N21_3.GoodRay e := ⟨(N20_0.continuous_of_generated he).2, (he s).1⟩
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
  · intro e hgen z hz
    have hmem : hull e.η ∈ N21_3.chartSet s := by
      change (0 : ℂ) ∈ (hull e.η : Set ℂ) ∧ reciprocalDisk (hull e.η : Set ℂ) s (exteriorInverse (hull e.η : Set ℂ) s)
      rw [hHull hgen]
      exact ⟨N21_3.zero_mem_trace e s, (atTip_of_gen hgen s).1⟩
    change ψ z (hull e.η) = _
    rw [he z (hull e.η) hmem hz, N21_3.chartFn, hHull hgen]
    rfl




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
theorem exists_measurable_exteriorCorrection_from_trace (p : Seed) (s : ℝ) :
    ∃ F : (ℝ → ℂ) → ℂ → ℂ, ∃ G : (ℝ → ℂ) → ℂ → ℝ, Measurable F ∧ Measurable G ∧
      (∀ η η' : ℝ → ℂ, EqOn η η' (Iic s) → F η = F η' ∧ G η = G η') ∧
      ∀ e : PlaneRay, e.generated →
        EqOn (F e.η) (localCoord (e.inv s)) (points punctured) ∧
        EqOn (G e.η) (fun w => -e.chartTerm p s (localCoord (e.inv s) w)) (points punctured) := by
  obtain ⟨R, hR, hcausal, hr⟩ := exists_measurable_recip_from_trace s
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
  · intro e he
    have hf := (atTip_of_gen he s).1
    have hh : EqOn (R e.η) (recipChart (e.inv s)) D := hr e he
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
      rw [points_punctured] at hw
      change (R e.η w)⁻¹ = chart (e.inv s) w
      rw [hh hw.1, recipChart_eq hf hw, inv_inv]
    · intro w hw
      rw [points_punctured] at hw
      change -(p.a * (q e.η w).im - p.σ * (l e.η w).im + p.b * (q e.η w).re + p.b * s - Real.pi * p.σ) =
        -e.chartTerm p s (chart (e.inv s) w)
      rw [hq w hw.1, hl w hw.1]
      simp only [PlaneRay.chartTerm, extQ, extL, extDisc_of_ne _ hw.2]


end IGBlueprint.Lib.N21_2Fin
