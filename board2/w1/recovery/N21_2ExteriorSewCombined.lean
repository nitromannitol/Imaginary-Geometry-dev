import IGBlueprint.Lib.N21_3CenterChart
import IGBlueprint.Lib.N21_1DiskLog
import IGBlueprint.Lib.N20_0PlaneMeas
import IGBlueprint.Lib.N21_3CmpRad

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_2
open IGBlueprint N21_3 Metric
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

end IGBlueprint.Lib.N29_2

namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 N29_2 N21_1Pair

/-- The normalized analytic exterior logarithms sew through the radial inverse transition.
The two respective corrections are its normalized logarithmic ratio and its Jacobian
logarithm, with the exact real capacity increment. -/
theorem exterior_logs_inverse_step {e : PlaneRay} (he : e.generated) (s : ℝ) (T : ℝ≥0) :
    let W := (e.inward s).W
    let G := radialInv W T
    ∀ w ∈ D,
      extQ e (s+T) w = extQ e s (G w) - logRatio D G (-(T : ℝ)) w - (T : ℂ) ∧
      extL e (s+T) w = extL e s (G w) - logDeriv D G (-(T : ℝ)) w - (T : ℂ) := by
  intro W G
  let t := s+(T : ℝ)
  let R := fun u => recipChart (e.inv u)
  have hU := (N20_0.continuous_of_generated he).1
  have hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T : ℝ)) := by
    change ContinuousOn (fun u : ℝ => e.w s-(e.U (s+(u.toNNReal : ℝ))-e.U s)) _
    exact (continuous_const.sub ((hU.comp (continuous_const.add (NNReal.continuous_coe.comp continuous_real_toNNReal))).sub continuous_const)).continuousOn
  have hs := ((he s).2.2.2 s le_rfl).2.1.1
  have ht := ((he t).2.2.2 t le_rfl).2.1.1
  have hG0 : G 0 = 0 := radialInv_zero hW
  have hGd : DifferentiableOn ℂ G D := radialInv_differentiableOn hW
  have hGD : MapsTo G D D := by
    intro w hw
    obtain ⟨y,hy⟩ := (radialInv_spec hW hw).1
    change radialInv W T w ∈ D
    rw [← hy.1]
    exact hy.2.1 ⟨le_rfl,T.coe_nonneg⟩
  have hGne {w : ℂ} (hw : w ∈ D) (hne : w ≠ 0) : G w ≠ 0 := fun h => hne (RadGen.injOn_radialInv hW hw (Metric.mem_ball_self one_pos) (h.trans hG0.symm))
  have hcomp : EqOn (R t) (R s ∘ G) D := by
    intro w hw
    have hstep := ((he t).2.2.2 s (show s ≤ t by dsimp [t]; linarith [T.coe_nonneg])).2.2.2 T (le_refl _) |>.2.2
    have heq := hstep w (subset_closure hw)
    change value (invert (e.inv t (pt w))) = value (invert (e.inv s (pt (G w))))
    rw [heq]
    rfl
  have hRs : DifferentiableOn ℂ (R s) D := differentiableOn_recipChart hs (zero_mem_trace e s)
  have hRt : DifferentiableOn ℂ (R t) D := differentiableOn_recipChart ht (zero_mem_trace e t)
  have hRs0 : R s 0 = 0 := recipChart_zero hs
  have hRt0 : R t 0 = 0 := recipChart_zero ht
  have hqlog (u : ℝ) (hu : reciprocalDisk (e.trace u) u (e.inv u)) : ContinuousOn (extQ e u) D :=
    (differentiableOn_extDisc hu (extLog_Q_spec hu).1 (extLog_Q_spec hu).2.1).continuousOn
  have hllog (u : ℝ) (hu : reciprocalDisk (e.trace u) u (e.inv u)) : ContinuousOn (extL e u) D :=
    (differentiableOn_extDisc hu (extLog_L_spec hu).1 (extLog_L_spec hu).2.1).continuousOn
  have hlogR := logRatio_radialInv hW
  have hlogD := radialInv_logDeriv_spec hW
  have hqEq := eq_of_exp_eq_on_D (g₂ := fun w => extQ e s (G w)-logRatio D G (-(T : ℝ)) w-(T : ℂ)) (hqlog t ht)
    (((hqlog s hs).comp hGd.continuousOn hGD).sub hlogR.1.continuousOn |>.sub continuousOn_const)
  have hlEq := eq_of_exp_eq_on_D (g₂ := fun w => extL e s (G w)-logDeriv D G (-(T : ℝ)) w-(T : ℂ)) (hllog t ht)
    (((hllog s hs).comp hGd.continuousOn hGD).sub hlogD.1.continuousOn |>.sub continuousOn_const)
  have hqexp (w : ℂ) (hw : w ∈ D) : Complex.exp (extQ e t w) =
      Complex.exp (extQ e s (G w)-logRatio D G (-(T : ℝ)) w-(T : ℂ)) := by
    by_cases hw0 : w = 0
    · subst w
      simp only [extQ,extDisc_zero,hG0,Complex.exp_zero,sub_zero]
      rw [hlogR.2.1,Complex.ofReal_neg]
      simp
    have hGw := hGD hw
    have hGw0 := hGne hw hw0
    have hRsne := recipChart_ne_zero hs (zero_mem_trace e s) ⟨hGw,hGw0⟩
    have hq : denQ e t w = denQ e s (G w)*(G w/w)*(Real.exp T : ℂ) := by
      unfold denQ
      rw [dslope_of_ne _ hw0,dslope_of_ne _ hGw0,slope_def_field,slope_def_field]
      change (Real.exp t : ℂ)*((R t w-R t 0)/(w-0)) =
        (Real.exp s : ℂ)*((R s (G w)-R s 0)/(G w-0))*(G w/w)*(Real.exp T : ℂ)
      rw [hRt0,hRs0]
      simp only [sub_zero]
      change (Real.exp t : ℂ)*(R t w/w) = _
      rw [hcomp hw,Function.comp_apply,show t = s+T from rfl,Real.exp_add,Complex.ofReal_mul]
      field_simp [hw0,hGw0]
    rw [exp_extQ_eq ht hw,Complex.exp_sub,Complex.exp_sub,exp_extQ_eq hs hGw,hlogR.2.2 w hw,if_neg hw0,hq,Complex.ofReal_exp]
    simp only [G] at *
    field_simp [hw0,hGw0,(denQ_props hs).2.1 _ hGw,Complex.exp_ne_zero]
  have hlexp (w : ℂ) (hw : w ∈ D) : Complex.exp (extL e t w) =
      Complex.exp (extL e s (G w)-logDeriv D G (-(T : ℝ)) w-(T : ℂ)) := by
    have hGw := hGD hw
    have hder : deriv (R t) w = deriv (R s) (G w)*deriv G w := by
      have h1 := ((hRs.differentiableAt (Metric.isOpen_ball.mem_nhds hGw)).hasDerivAt.comp w
        (hGd.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt)
      have heq : R t =ᶠ[𝓝 w] R s ∘ G := eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z hz => hcomp hz
      exact (h1.congr_of_eventuallyEq heq).deriv
    have hl : denL e t w = denL e s (G w)*deriv G w*(Real.exp T : ℂ) := by
      unfold denL
      change (Real.exp t : ℂ)*deriv (R t) w = _
      rw [hder,show t = s+T from rfl,Real.exp_add,Complex.ofReal_mul]
      ring
    rw [exp_extL_eq ht hw,Complex.exp_sub,Complex.exp_sub,exp_extL_eq hs hGw,hlogD.2.2 w hw,hl,Complex.ofReal_exp]
    have hGder : deriv G w ≠ 0 := by rw [← hlogD.2.2 w hw]; exact Complex.exp_ne_zero _
    change deriv (radialInv W T) w ≠ 0 at hGder
    dsimp only [G]
    field_simp [(denL_props hs).2.1 _ hGw,hGder,Complex.exp_ne_zero]
  have hq0 : extQ e t 0 = extQ e s (G 0)-logRatio D G (-(T : ℝ)) 0-(T : ℂ) := by
    rw [hG0, hlogR.2.1]
    simp [extQ,extDisc_zero]
  have hl0 : extL e t 0 = extL e s (G 0)-logDeriv D G (-(T : ℝ)) 0-(T : ℂ) := by
    rw [hG0,hlogD.2.1]
    simp [extL,extDisc_zero]
  intro w hw
  exact ⟨hqEq hqexp hq0 w hw,hlEq hlexp hl0 w hw⟩

end IGBlueprint.Lib.N21_2
