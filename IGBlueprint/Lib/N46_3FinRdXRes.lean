import IGBlueprint.Lib.N53_3FinBnk
import IGBlueprint.Lib.N53_3FinChC

/-!
# Node 46.3, `ReadStep`: a height of the logarithmic chart, read in the half-plane

`cay_germ`: near a real point the Cayley map is `exp (i κ)` with a real conformal germ `κ`. `bv_up`: a boundary value of the restriction to a half disc is
a boundary value of the field. **`bank_res`**: if the logarithmic chart has the height `v` at `x₀`, and the harmonic function of the marks is there
`-v` minus the coordinate term, then the residual field has the boundary value zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (Chart lift cis_eq exp_cl)
open IGBlueprint.Lib.N53_2Fin (exp_D lift_val)
open IGBlueprint.Lib.N53_3Fin (res cy_eq harm_eq tw mean_cont tw_cont)
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB HB_pts hb)
open IGBlueprint.Lib.N53_3Fin.Ch (thE tw_E)
open IGBlueprint.Lib.N59_2Fin (RH)

theorem den0 (y : ℝ) : (y : ℂ) + Complex.I ≠ 0 := fun h => by
  have := congrArg Complex.im h; simp at this

theorem num0 (y : ℝ) : (y : ℂ) - Complex.I ≠ 0 := fun h => by
  have := congrArg Complex.im h; simp at this

/-- **The logarithm of the Cayley map at a real point.** -/
theorem cay_germ {y x₀ : ℝ} (h : cy y = cis x₀) : ∃ (κ : ℂ → ℂ) (R : ℝ), 0 < R ∧ RH κ y R ∧ (∀ z ∈ hb y R, 0 < (κ z).im) ∧
    (∀ z ∈ ball (y : ℂ) R, z.im < 0 → (κ z).im < 0) ∧ 0 < (deriv κ y).re ∧ κ y = x₀ ∧ ∀ z ∈ ball (y : ℂ) R, Complex.exp (Complex.I * κ z) = cy z := by
  set c : ℂ := cis x₀ with hc
  have hcn : ‖c‖ = 1 := by rw [hc]; unfold cis; exact Complex.norm_exp_ofReal_mul_I x₀
  have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hcn; exact zero_ne_one hcn
  have hd0 : HasDerivAt cy (2 * Complex.I / ((y : ℂ) + Complex.I) ^ 2) y := by
    have h1 : HasDerivAt (fun w : ℂ => (w - Complex.I) / (w + Complex.I)) ((1 * ((y : ℂ) + Complex.I) - ((y : ℂ) - Complex.I) * 1) / ((y : ℂ) + Complex.I) ^ 2) y :=
      ((hasDerivAt_id (y : ℂ)).sub_const _).div ((hasDerivAt_id (y : ℂ)).add_const _) (den0 y)
    rw [show cy = fun w : ℂ => (w - Complex.I) / (w + Complex.I) from funext fun w => cy_eq w]
    convert h1 using 1; ring
  have hq0 : cy y / c = 1 := by rw [h, div_self hc0]
  have h1 : ∀ᶠ z in 𝓝 (y : ℂ), z + Complex.I ≠ 0 := (by fun_prop : ContinuousAt (fun z : ℂ => z + Complex.I) y).eventually_ne (den0 y)
  have h2 : ∀ᶠ z in 𝓝 (y : ℂ), cy z / c ∈ Complex.slitPlane := by
    refine (hd0.continuousAt.div_const c).eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)
    rw [hq0]; exact Complex.one_mem_slitPlane
  obtain ⟨R, hR, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  have hy0 : (y : ℂ) ∈ ball (y : ℂ) R := mem_ball_self hR
  have him : ∀ z, ((x₀ : ℂ) - Complex.I * Complex.log (cy z / c)).im = -Real.log ‖cy z‖ := fun z => by
    simp [Complex.log_re, hcn]
  have hcz : ∀ z ∈ ball (y : ℂ) R, 0 < ‖cy z‖ := fun z hz => norm_pos_iff.2 fun e => Complex.slitPlane_ne_zero (h3 z hz).2 (by rw [e, zero_div])
  refine ⟨fun z => x₀ - Complex.I * Complex.log (cy z / c), R, hR, ⟨?_, fun x hx => ?_⟩, fun z hz => ?_, fun z hz hz0 => ?_, ?_, ?_, fun z hz => ?_⟩
  · have hdc : DifferentiableOn ℂ cy (ball (y : ℂ) R) := by
      rw [show cy = fun w : ℂ => (w - Complex.I) / (w + Complex.I) from funext fun w => cy_eq w]
      exact DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz => (h3 z hz).1
    exact (differentiableOn_const _).sub ((differentiableOn_const _).mul ((hdc.div_const c).clog fun z hz => (h3 z hz).2))
  · show ((x₀ : ℂ) - _).im = 0
    rw [him]
    have : ‖cy (x : ℂ)‖ = 1 := by
      rw [cy_eq, N26_2.cay, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (den0 x)), Complex.norm_def, Complex.norm_def]
      congr 1; simp [Complex.normSq_apply]
    rw [this, Real.log_one, neg_zero]
  · show 0 < ((x₀ : ℂ) - _).im
    rw [him, neg_pos]
    refine Real.log_neg (hcz z hz.1) ?_
    rw [cy_eq]; exact (N26_2.norm_cay_lt_iff (h3 z hz.1).1).2 hz.2
  · show ((x₀ : ℂ) - _).im < 0
    rw [him, neg_lt_zero]
    refine Real.log_pos ?_
    have h4 := (h3 z hz).1
    rw [cy_eq, N26_2.cay, norm_div, one_lt_div (norm_pos_iff.2 h4), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    nlinarith
  · have h4 := ((hd0.div_const c).clog (by rw [hq0]; exact Complex.one_mem_slitPlane))
    have h5 := ((h4.const_mul Complex.I).const_sub (x₀ : ℂ)).deriv
    rw [h5, hq0, div_one, ← h, cy_eq, N26_2.cay]
    have e : -(Complex.I * (2 * Complex.I / ((y : ℂ) + Complex.I) ^ 2 / (((y : ℂ) - Complex.I) / ((y : ℂ) + Complex.I)))) = ((2 / (y ^ 2 + 1) : ℝ) : ℂ) := by
      have a1 := den0 y
      have a2 := num0 y
      have a3 : ((y : ℂ) ^ 2 + 1) = ((y : ℂ) + Complex.I) * ((y : ℂ) - Complex.I) := by linear_combination Complex.I_sq
      push_cast
      rw [a3]
      field_simp
      linear_combination -Complex.I_sq
    rw [e, Complex.ofReal_re]; positivity
  · show (x₀ : ℂ) - Complex.I * Complex.log (cy y / c) = x₀
    rw [hq0, Complex.log_one, mul_zero, sub_zero]
  · show Complex.exp (Complex.I * (x₀ - Complex.I * Complex.log (cy z / c))) = _
    have e : Complex.I * (x₀ - Complex.I * Complex.log (cy z / c)) = x₀ * Complex.I + Complex.log (cy z / c) := by linear_combination -(Complex.log (cy z / c)) * Complex.I_sq
    rw [e, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (h3 z hz).2)]
    show c * _ = _
    field_simp

/-- **A boundary value of a restriction.** -/
theorem bv_up {U V : Window} (hVU : V ≤ U) {T : Fld U} {I : Set ℝ} {b : ℝ} (h : boundaryValue (restrictField V T) I b) : boundaryValue T I b := by
  intro K hK hKH hKI Φ hΦ hc
  obtain ⟨h1, h2⟩ := h K hK hKH hKI Φ hΦ hc
  refine ⟨h1.mono fun n hn => hn.trans hVU, h2.congr' ?_⟩
  filter_upwards [h1] with n hn
  rw [N2_3R.restrictField_apply hVU]
  congr 2
  ext z
  rw [N21_2.asTest_apply_of_le hVU, N59_2Fin.asTest_thin (hn.trans hVU), N59_2Fin.asTest_thin hn]

/-- The harmonic function of the marks is continuous up to the circle off the marks. -/
theorem mean_closed {o : OuterView} {q : Seed} {ζ : ℂ} (hw : ζ ≠ cis o.w) (hv : ζ ≠ cis o.v) (hζ : ‖ζ‖ ≤ 1) : ContinuousAt (o.mean q) ζ := by
  have key : ∀ t : ℝ, ζ ≠ cis t → ContinuousAt (fun ζ : ℂ => (1 - ζ * cis (-t)).arg) ζ := fun t ht => by
    have hn : ‖ζ * cis (-t)‖ ≤ 1 := by
      rw [norm_mul]; unfold cis; rw [Complex.norm_exp_ofReal_mul_I, mul_one]; exact hζ
    refine (Complex.continuousAt_arg ?_).comp (by fun_prop : ContinuousAt (fun ζ : ℂ => 1 - ζ * cis (-t)) ζ)
    have hr := (Complex.re_le_norm (ζ * cis (-t))).trans hn
    rcases hr.lt_or_eq with h | h
    · left; rw [Complex.sub_re, Complex.one_re]; linarith
    · exfalso
      have h2 : (ζ * cis (-t)).im = 0 := by
        have h3 : ‖ζ * cis (-t)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ζ * cis (-t))]
        rw [Complex.sq_norm, Complex.normSq_apply, h] at h3
        nlinarith [mul_self_nonneg (ζ * cis (-t)).im]
      have h4 : ζ * cis (-t) = 1 := Complex.ext (by rw [h]; simp) (by rw [h2]; simp)
      have h5 : cis (-t) * cis t = 1 := by rw [← N21_2.cis_add]; simp [cis]
      exact ht (by linear_combination cis t * h4 - ζ * h5)
  rw [show o.mean q = fun ζ => _ from funext fun ζ => harm_eq o.w o.v q.ρ q.q (q.C + q.P) ζ]
  exact ((continuousAt_const.sub ((key _ hw).const_mul _))).sub ((key _ hv).const_mul _)

/-- **The height of the chart, read in the half-plane.** -/
theorem bank_res {U : Window} {o : OuterView} (h : Chart U o.time o.f) {p q : Seed} {T : PlaneField} {y x₀ v : ℝ} (hy : cy y = cis x₀)
    (hR : RdAt T (Complex.exp ∘ lift o.f o.time) (Et p (thE o.f o.time) (lift o.f o.time)) x₀ v)
    (hw : cis x₀ ≠ cis o.w) (hv : cis x₀ ≠ cis o.v)
    (hm : ∀ᶠ x : ℝ in 𝓝 x₀, o.mean q (cis x) + (p.A + p.σ) * x + p.σ * (π / 2) + v = 0) :
    ∃ J : Set ℝ, IsOpen J ∧ y ∈ J ∧ boundaryValue (res o p q T) J 0 := by
  obtain ⟨κ, R, hR0, k1, k2, k3, k4, k5, k6⟩ := cay_germ hy
  have hyb : (y : ℂ) ∈ ball (y : ℂ) R := mem_ball_self hR0
  have hκc : ContinuousAt κ y := (k1.diff.differentiableAt (isOpen_ball.mem_nhds hyb)).continuousAt
  have hcyc : ContinuousAt cy y := by
    have h1 : ContinuousAt (fun z => Complex.exp (Complex.I * κ z)) y := (continuousAt_const.mul hκc).cexp
    refine h1.congr ?_
    filter_upwards [isOpen_ball.mem_nhds hyb] with z hz using k6 z hz
  -- a smaller ball
  have e1 : ∀ᶠ z in 𝓝 (y : ℂ), cy z ≠ cis o.w ∧ cy z ≠ cis o.v :=
    (hcyc.eventually_ne (by rw [hy]; exact hw)).and (hcyc.eventually_ne (by rw [hy]; exact hv))
  have e2 : ∀ᶠ z in 𝓝 (y : ℂ), o.mean q (cis (κ z).re) + (p.A + p.σ) * (κ z).re + p.σ * (π / 2) + v = 0 := by
    have h1 : Tendsto (fun z => (κ z).re) (𝓝 (y : ℂ)) (𝓝 x₀) := by
      have := (Complex.continuous_re.tendsto (κ y)).comp hκc.tendsto
      rwa [k5, Complex.ofReal_re] at this
    exact h1.eventually hm
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and e2)
  set ρ := min r R with hρ
  have hρ0 : 0 < ρ := lt_min hr hR0
  have s1 : ball (y : ℂ) ρ ⊆ ball (y : ℂ) R := ball_subset_ball (min_le_right _ _)
  have s2 : ball (y : ℂ) ρ ⊆ ball (y : ℂ) r := ball_subset_ball (min_le_left _ _)
  have hle : ∀ z ∈ ball (y : ℂ) ρ, 0 ≤ z.im → ‖cy z‖ ≤ 1 := fun z hz h0 => by
    rw [← k6 z (s1 hz), Complex.norm_exp, Real.exp_le_one_iff]
    have h5 : 0 ≤ (κ z).im := by
      rcases h0.eq_or_lt with h6 | h6
      · have h7 : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h6])
        rw [h7]; exact (k1.real _ (by rw [← h7]; exact s1 hz)).ge
      · exact (k2 z ⟨s1 hz, h6⟩).le
    simpa using h5
  have hgm := hR.germ (x := y) (κ := κ) (R := ρ) (γ := fun z => o.mean q (cy z) + ((p.A + p.σ) * (κ z).re + p.σ * (π / 2) - p.b * (κ z).im)) (c := -v)
    hρ0 ⟨k1.diff.mono s1, fun x hx => k1.real x (s1 hx)⟩ (fun z hz => k2 z ⟨s1 hz.1, hz.2⟩) (fun z hz => k3 z (s1 hz)) k4 k5 ?_ ?_
  · rw [add_neg_cancel] at hgm
    -- the residual field in a half disc
    have hF := N46_3Fin.chart_conf h.norm
    have hmp : MapsTo cy H D := fun w hw => (N46_3Fin.cb_cy hw).1
    have hle2 : ∀ ε, HB y ε ≤ hWin := fun ε z hz => by
      have h1 : z ∈ points (HB y ε) := hz
      rw [HB_pts] at h1; exact h1.2
    have hval : ∀ z ∈ hb y ρ, (localCoord o.f ∘ cy) z = ((Complex.exp ∘ lift o.f o.time) ∘ κ) z := fun z hz => by
      have h1 := lift_val h (k2 z ⟨s1 hz.1, hz.2⟩)
      rw [k6 z (s1 hz.1), (N34_5Fin.chart_val h.norm (hmp hz.2)).2] at h1
      exact (OnePoint.coe_injective h1).symm
    have hcon : RdAt T (localCoord o.f ∘ cy) (fun w => -tw o p (cy w) + o.mean q (cy w)) y 0 := by
      refine hgm.congr hρ0 hval fun z hz => ?_
      have h1 := tw_E h p (k2 z ⟨s1 hz.1, hz.2⟩)
      rw [k6 z (s1 hz.1)] at h1
      show -tw o p (cy z) + _ = _ + (_ + _)
      rw [h1]; ring
    obtain ⟨ε, hε, g1, g2, g3, g4, g5⟩ := hcon
    refine ⟨Ioo (y - ε) (y + ε), isOpen_Ioo, ⟨by linarith, by linarith⟩, bv_up (hle2 ε) ?_⟩
    have hP : points hWin = H := rfl
    have hd : DifferentiableOn ℂ (localCoord o.f ∘ cy) (points hWin) := by rw [hP]; exact hF.1.comp N46_3Fin.cy_bij.1 hmp
    have hi : InjOn (localCoord o.f ∘ cy) (points hWin) := by rw [hP]; exact hF.2.injOn.comp N46_3Fin.cy_bij.2.injOn hmp
    have hg : ContinuousOn (fun w => -tw o p (cy w) + o.mean q (cy w)) (points hWin) := by
      rw [hP]; exact ((tw_cont h.norm).comp N46_3Fin.cy_bij.1.continuousOn hmp).neg.add ((mean_cont q).comp N46_3Fin.cy_bij.1.continuousOn hmp)
    unfold res
    rw [N53_3Fin.Rd.restr (hle2 ε) hd hi (fun _ _ => mem_univ _) hg]
    exact g5
  · intro z hz
    have a1 : ContinuousAt κ z := (k1.diff.differentiableAt (isOpen_ball.mem_nhds (s1 hz.1))).continuousAt
    have a2 : ContinuousAt cy z := by
      refine ((continuousAt_const.mul a1).cexp : ContinuousAt (fun z => Complex.exp (Complex.I * κ z)) z).congr ?_
      filter_upwards [isOpen_ball.mem_nhds (s1 hz.1)] with z hz using k6 z hz
    have a3 := (mean_closed (q := q) (h4 z (s2 hz.1)).1.1 (h4 z (s2 hz.1)).1.2 (hle z hz.1 hz.2)).comp a2
    exact (a3.add (((continuousAt_const.mul (Complex.continuous_re.continuousAt.comp a1)).add continuousAt_const).sub
      (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp a1)))).continuousWithinAt
  · intro t ht
    have h5 := (h4 t (s2 ht)).2
    have h6 := k1.real t (s1 ht)
    have h7 : κ t = ((κ t).re : ℂ) := Complex.ext (by simp) (by simp [h6])
    have h8 : cy t = cis (κ t).re := by rw [← k6 t (s1 ht), h7, cis_eq, Complex.ofReal_re]
    show o.mean q (cy t) + ((p.A + p.σ) * (κ t).re + p.σ * (π / 2) - p.b * (κ t).im) = -v
    rw [h8, h6]; linarith

end IGBlueprint.Lib.N46_3Fin.RdX
