import IGBlueprint.Lib.N29_7FinArg
import IGBlueprint.Lib.N29_1Capacity

/-! The normalized argument of the cover map at two old points of the trace is the normalized
argument of the tip line, up to the order of the two points on the real line. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N28_1Fin

variable {e : PlaneRay}

/-- The almost sure properties of a plane ray which are used below. -/
structure Fine (e : PlaneRay) : Prop where
  good : GoodPlane e
  log : LogProps e

theorem Fine.gen (h : Fine e) : e.generated := h.good.gen
theorem Fine.ne (h : Fine e) : ∀ t, e.η t ≠ 0 := h.good.ne
theorem Fine.cont (h : Fine e) : Continuous e.tipLog := continuous_tipLog h.gen h.ne
theorem Fine.line (h : Fine e) : ProperLine e.tipLog :=
  ⟨h.cont, injective_tipLog h.log h.cont, tendsto_re_tipLog_atBot h.log, tendsto_re_tipLog_atTop h.log⟩
theorem Fine.exp (h : Fine e) (t : ℝ) : cexp (e.tipLog t) = e.η t :=
  exp_tipLog (N24_5Ray.atTip_of_generated h.gen t) (h.ne t)

/-- The normalized secant argument of the tip line. -/
def arc (e : PlaneRay) : ℝ → ℝ → ℝ := logSecants univ e.tipLog

theorem argOf_div {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) : ArgOf (x - y) (z / w) := by
  refine ⟨div_ne_zero hz.1 hw.1, ?_⟩
  have h1 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw.1
  have h2 : cis y ≠ 0 := Complex.exp_ne_zero _
  conv_lhs => rw [hz.2, hw.2]
  have h3 : cis (x - y) = cis x / cis y := by
    unfold cis
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  rw [h3, norm_div]
  push_cast
  field_simp

/-- The principal argument is continuous on the closed upper half plane without the origin. -/
theorem contOn_arg : ContinuousOn Complex.arg {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  rintro z ⟨h1, h2⟩
  by_cases h : z ∈ slitPlane
  · exact (Complex.continuousAt_arg h).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    have h3 : z.re < 0 := lt_of_le_of_ne h.1 fun h0 => h2 (Complex.ext h0 h.2)
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h3 h.2).mono fun w hw => hw.1

theorem arg_mem {z : ℂ} (h : 0 ≤ z.im) : z.arg ∈ Icc 0 π := ⟨Complex.arg_nonneg_iff.2 h, Complex.arg_le_pi z⟩

theorem arc_cont (h : Fine e) : ContinuousOn (Function.uncurry (arc e)) (secantDomain univ) :=
  (logSecants_spec h.line).1.1

theorem arc_arg (h : Fine e) {s t : ℝ} (hst : s < t) : ArgOf (arc e s t) (e.tipLog t - e.tipLog s) :=
  (logSecants_spec h.line).1.2 (s, t) ⟨mem_univ _, mem_univ _, hst⟩

/-- Secants to late points have principal arguments. -/
theorem arc_late (h : Fine e) (s : ℝ) : ∃ T, ∀ t ≥ T, s < t ∧ |arc e s t| < π / 2 := by
  have hc := Complex.continuous_re.comp h.cont
  obtain ⟨A, hA⟩ := eventually_atBot.1 (h.line.lo.eventually (eventually_le_atBot 0))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := A) (b := s)).bddAbove_image hc.continuousOn
  have hbd : ∀ r ≤ s, (e.tipLog r).re ≤ max M 0 := by
    intro r hr
    rcases le_total r A with h1 | h1
    · exact (hA r h1).trans (le_max_right _ _)
    · exact (hM ⟨r, ⟨h1, hr⟩, rfl⟩).trans (le_max_left _ _)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h.line.hi.eventually (eventually_gt_atTop (max M 0)))
  refine ⟨max T (s + 1), fun t ht => ?_⟩
  have hst : s < t := by linarith [(le_max_right T (s + 1)).trans ht]
  have hre : ∀ r ∈ Iic s, 0 < (e.tipLog t - e.tipLog r).re := fun r hr => by
    have h1 := hT t ((le_max_left _ _).trans ht)
    have h2 := hbd r hr
    simp only [Function.comp_apply] at h1
    rw [Complex.sub_re]; linarith
  have hx : ContinuousOn (fun r => arc e r t) (Iic s) :=
    (arc_cont h).comp (f := fun r => (r, t)) (by fun_prop) fun r (hr : r ≤ s) =>
      ⟨mem_univ _, mem_univ _, lt_of_le_of_lt hr hst⟩
  have hy : ContinuousOn (fun r => (e.tipLog t - e.tipLog r).arg) (Iic s) := fun r hr =>
    Filter.Tendsto.comp (Complex.continuousAt_arg (Or.inl (hre r hr)))
      ((continuous_const.sub h.cont).continuousWithinAt (s := Iic s) (x := r))
  obtain ⟨j, hj⟩ := arg_const isPreconnected_Iic hx hy
    (fun r (hr : r ≤ s) => arc_arg h (lt_of_le_of_lt hr hst))
    (fun r hr => argOf_principal fun h0 => by have := hre r hr; rw [h0] at this; simp at this)
  obtain ⟨r, hr1, hr2⟩ := (((logSecants_spec h.line).2 t).and (eventually_le_atBot s)).exists
  have h3 := hj r hr2
  have h4 : (j : ℝ) * (2 * π) = 0 := by
    have : arc e r t = (e.tipLog t - e.tipLog r).arg := hr1
    linarith
  refine ⟨hst, ?_⟩
  rw [hj s self_mem_Iic, h4, add_zero]
  exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre s self_mem_Iic))

/-- Old points sit on the real line. -/
theorem real_of_old (h : Fine e) {s t : ℝ} (hts : t ≤ s) {y : ℂ} (hv : Vis e s y)
    (hy : cexp (Psi e s y) = e.η t) : y.im = 0 := by
  by_contra hne
  have h1 := (gen_disk h.gen s).1.1.2.2.1.mapsTo
    (mem_image_of_mem pt (exp_mem_D (lt_of_le_of_ne hv.1 (Ne.symm hne))))
  rw [inv_exp h.gen hv, hy] at h1
  exact connectedComponentIn_subset _ _ h1 (mem_image_of_mem pt (mem_trace e hts))

theorem ofReal_re_of {y : ℂ} (h : y.im = 0) : ((y.re : ℝ) : ℂ) = y := Complex.ext (by simp) (by simp [h])

theorem exp_real (x : ℝ) : cexp (I * (x : ℂ)) = cis x := by unfold cis; rw [mul_comm]

/-- The tip has one access. -/
theorem tip_unique (h : Fine e) {s : ℝ} {y : ℂ} (hv : Vis e s y) (hy : Psi e s y = e.tipLog s) :
    y = ((-e.U s : ℝ) : ℂ) := by
  have him := real_of_old h le_rfl hv (by rw [hy, h.exp])
  have h1 := inv_exp h.gen hv
  rw [hy, h.exp, ← ofReal_re_of him, exp_real] at h1
  have h2 := access_unique h.good s (cis_mem_circle _) h1
  rw [cis_w, ← exp_real, ← exp_real] at h2
  obtain ⟨k, hk⟩ := exp_eq_period h2
  rw [ofReal_re_of him] at hk
  rw [hk, Psi_period, Psi_tip] at hy
  have h3 : (2 * π * k * I : ℂ) = 0 := by linear_combination -hy
  have h4 : (k : ℂ) = 0 := by simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h3
  rw [hk, h4]; ring

/-- **An old point and the tip.** -/
theorem Lam_tip (h : Fine e) {s t : ℝ} (hts : t < s) {y : ℂ} (hv : Vis e s y) (hy : Psi e s y = e.tipLog t) :
    Lam e s (y, ((-e.U s : ℝ) : ℂ)) = arc e t s - (((-e.U s : ℝ) : ℂ) - y).arg := by
  have hL := Lam_spec h.gen s
  have hreal := real_of_old h hts.le hv (by rw [hy, h.exp])
  have hvo := vis_om h.gen h.ne s
  have hPo := Psi_om h.gen h.ne s
  have hT : ∀ c : ℝ≥0, t < s + c := fun c => by linarith [c.coe_nonneg]
  have hTp : ∀ c : ℝ≥0, (y, om e s c) ∈ Tp e s := fun c => Or.inr ⟨hv, hvo c, by
    simp only
    rw [hy, hPo]
    exact fun h0 => (hT c).ne (h.line.inj h0)⟩
  have hne : ∀ c : ℝ≥0, om e s c ≠ y := fun c h0 => by
    have := Tp_ne h.gen (hTp c)
    rcases hTp c with h1 | h1
    · have h2 : (0 : ℝ) < y.im := h1.1
      linarith
    · exact h1.2.2 (by simp only; rw [h0])
  have hsec : ∀ c : ℝ≥0, om e s c - y ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := fun c =>
    ⟨by rw [Complex.sub_im, hreal, sub_zero]; exact (hvo c).1, sub_ne_zero.2 (hne c)⟩
  have hx : ContinuousOn (fun c : ℝ≥0 => Lam e s (y, om e s c)) univ :=
    hL.cont.comp (f := fun c : ℝ≥0 => (y, om e s c)) (continuous_const.prodMk (om_cont h.gen s)).continuousOn
      fun c _ => hTp c
  have hy' : ContinuousOn (fun c : ℝ≥0 => arc e t (s + c) - (om e s c - y).arg) univ := by
    refine ContinuousOn.sub ?_ ?_
    · exact (arc_cont h).comp (f := fun c : ℝ≥0 => (t, s + (c : ℝ))) (by fun_prop) fun c _ =>
        ⟨mem_univ _, mem_univ _, hT c⟩
    · exact contOn_arg.comp ((om_cont h.gen s).sub continuous_const).continuousOn fun c _ => hsec c
  obtain ⟨j, hj⟩ := arg_const isPreconnected_univ hx hy' (fun c _ => hL.arg _ (hTp c)) (fun c _ => by
    simp only
    rw [dslope_of_ne _ (hne c), slope_def_field, hy, hPo]
    exact argOf_div (arc_arg h (hT c)) (argOf_principal (hsec c).2))
  obtain ⟨R, hR⟩ := hL.norm y hv
  obtain ⟨T, hT'⟩ := arc_late h t
  obtain ⟨c, hc1, hc2⟩ := (((om_infty h.gen h.log s).eventually (eventually_ge_atTop R)).and
    ((tendsto_atTop_add_const_left _ s (NNReal.tendsto_coe_atTop.2 tendsto_id)).eventually
      (eventually_ge_atTop T))).exists
  have h1 := hj c (mem_univ _)
  have h2 := abs_lt.1 (hR _ hc1)
  have h3 := abs_lt.1 (hT' _ hc2).2
  have h4 := arg_mem (hsec c).1
  have hpi := Real.pi_pos
  have h5 := eq_of_near_turn h1 (by
    simp only [id] at h3 ⊢
    rw [abs_lt]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2])
  have h6 : (j : ℝ) * (2 * π) = 0 := by linarith
  have h7 := hj 0 (mem_univ _)
  simp only [om_zero h.gen, NNReal.coe_zero, add_zero, h6] at h7
  exact h7

/-- **Two old points.** -/
theorem Lam_old (h : Fine e) {s t₁ t₂ : ℝ} (h12 : t₁ < t₂) (h2s : t₂ ≤ s) {y₁ y₂ : ℂ} (hv₁ : Vis e s y₁)
    (hv₂ : Vis e s y₂) (hy₁ : Psi e s y₁ = e.tipLog t₁) (hy₂ : Psi e s y₂ = e.tipLog t₂) :
    Lam e s (y₁, y₂) = arc e t₁ t₂ - (y₂ - y₁).arg := by
  obtain ⟨c, rfl⟩ : ∃ c : ℝ≥0, s = t₂ + c := ⟨⟨s - t₂, by linarith⟩, by change s = t₂ + (s - t₂); ring⟩
  have hL := Lam_spec h.gen (t₂ + c)
  have hL' := Lam_spec h.gen t₂
  obtain ⟨hGc, -, -, hGm, -⟩ := Gm_spec h.gen t₂ c
  have hw₁ := vis_Gm h.gen hv₁
  have hw₂ := vis_Gm h.gen hv₂
  have hz₁ := Psi_step h.gen t₂ c hv₁
  have hz₂ := Psi_step h.gen t₂ c hv₂
  rw [hy₁] at hz₁
  rw [hy₂] at hz₂
  have e₂ := tip_unique h hw₂ hz₂.symm
  have key := Lam_tip h h12 hw₁ hz₁.symm
  rw [← e₂] at key
  have r₁ := real_of_old h (h12.le.trans h2s) hv₁ (by rw [hy₁, h.exp])
  have r₂ := real_of_old h h2s hv₂ (by rw [hy₂, h.exp])
  have q₁ := real_of_old h h12.le hw₁ (by rw [← hz₁, h.exp])
  set G := Gm e t₂ c with hG
  have hnt : e.tipLog t₁ ≠ e.tipLog t₂ := fun h0 => h12.ne (h.line.inj h0)
  have hp : (y₁, y₂) ∈ Tp e (t₂ + c) := Or.inr ⟨hv₁, hv₂, by simp only; rwa [hy₁, hy₂]⟩
  have hp' : (G y₁, G y₂) ∈ Tp e t₂ := Or.inr ⟨hw₁, hw₂, by simp only; rwa [← hz₁, ← hz₂]⟩
  -- interior points are not on the trace
  have hint : ∀ (s : ℝ) (y w : ℂ), y.im = 0 → Vis e s y → t₁ ≤ s → Psi e s y = e.tipLog t₁ → w ∈ H →
      (y, w) ∈ Tp e s ∧ w ≠ y := by
    intro s y w hy0 hyv hts hyt hw
    refine ⟨Or.inr ⟨hyv, vis_of_pos h.gen s hw, fun h0 => ?_⟩, fun h0 => ?_⟩
    · have := real_of_old h hts (vis_of_pos h.gen s hw) (by
        change Psi e s y = Psi e s w at h0
        rw [← h0, hyt, h.exp])
      have h1 : (0 : ℝ) < w.im := hw
      linarith
    · have h1 : (0 : ℝ) < w.im := hw
      rw [h0] at h1; linarith
  have hsub : ∀ {y w : ℂ}, y.im = 0 → w ≠ y → 0 ≤ w.im → w - y ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := fun hy0 hne hw =>
    ⟨by rw [Complex.sub_im, hy0, sub_zero]; exact hw, sub_ne_zero.2 hne⟩
  have hGH : ContinuousOn G H := hGc.mono fun z (hz : 0 < z.im) => hz.le
  have hx : ContinuousOn (fun w => Lam e (t₂ + c) (y₁, w) - Lam e t₂ (G y₁, G w)) H := by
    refine ContinuousOn.sub ?_ ?_
    · exact hL.cont.comp (f := fun w => (y₁, w)) (by fun_prop) fun w hw =>
        (hint _ _ _ r₁ hv₁ (h12.le.trans h2s) hy₁ hw).1
    · exact hL'.cont.comp (f := fun w => (G y₁, G w)) (continuousOn_const.prodMk hGH) fun w hw =>
        (hint _ _ _ q₁ hw₁ h12.le hz₁.symm (hGm hw)).1
  have hy : ContinuousOn (fun w => (G w - G y₁).arg - (w - y₁).arg) H := by
    refine ContinuousOn.sub ?_ ?_
    · exact contOn_arg.comp (hGH.sub continuousOn_const) fun w hw =>
        hsub q₁ (hint _ _ _ q₁ hw₁ h12.le hz₁.symm (hGm hw)).2 (show 0 < (G w).im from hGm hw).le
    · exact contOn_arg.comp (by fun_prop) fun w (hw : 0 < w.im) =>
        hsub r₁ (hint _ _ _ r₁ hv₁ (h12.le.trans h2s) hy₁ hw).2 hw.le
  obtain ⟨j, hj⟩ := arg_const convex_H.isPreconnected hx hy
    (z := fun w => (G w - G y₁) / (w - y₁)) (fun w hw => by
      obtain ⟨a1, a2⟩ := hint _ _ _ r₁ hv₁ (h12.le.trans h2s) hy₁ hw
      obtain ⟨b1, b2⟩ := hint _ _ _ q₁ hw₁ h12.le hz₁.symm (hGm hw)
      have c1 := argOf_div (hL.arg _ a1) (hL'.arg _ b1)
      simp only at c1
      rw [dslope_of_ne _ a2, dslope_of_ne _ b2, slope_def_field, slope_def_field,
        Psi_step_int h.gen t₂ c hw, hy₁, ← hz₁] at c1
      convert c1 using 1
      have d1 : Psi e t₂ (Gm e t₂ c w) - e.tipLog t₁ ≠ 0 := by
        refine sub_ne_zero.2 fun h0 => ?_
        exact Tp_ne h.gen b1 b2.symm (by simp only; rw [← hz₁]; exact h0.symm)
      have d2 := sub_ne_zero.2 a2
      have d3 := sub_ne_zero.2 b2
      rw [← hG] at d1 ⊢
      field_simp) (fun w hw => argOf_div
        (argOf_principal (sub_ne_zero.2 (hint _ _ _ q₁ hw₁ h12.le hz₁.symm (hGm hw)).2))
        (argOf_principal (sub_ne_zero.2 (hint _ _ _ r₁ hv₁ (h12.le.trans h2s) hy₁ hw).2)))
  -- the normalization
  obtain ⟨R₁, hR1⟩ := hL.norm y₁ hv₁
  obtain ⟨R₂, hR2⟩ := hL'.norm _ hw₁
  obtain ⟨R₃, hR3p, hR3⟩ := Gm_infty h.gen t₂ c one_pos
  have hj0 : (j : ℝ) * (2 * π) = 0 := by
    set w : ℂ := ((|R₁| + |R₂| + R₃ + 1 : ℝ) : ℂ) * I with hw
    have hwi : w.im = |R₁| + |R₂| + R₃ + 1 := by simp [hw]
    have hwH : w ∈ H := by change 0 < w.im; rw [hwi]; positivity
    have a1 := abs_lt.1 (hR1 w (by rw [hwi]; linarith [le_abs_self R₁, abs_nonneg R₂]))
    have a3 := hR3 w (by rw [hwi]; linarith [abs_nonneg R₁, abs_nonneg R₂])
    have a2 := abs_lt.1 (hR2 (G w) (by
      have h4 := (Complex.abs_im_le_norm _).trans a3
      have h5 : (Gm e t₂ c w - (w + I * c)).im = (Gm e t₂ c w).im - (w.im + c) := by simp
      rw [h5] at h4
      have h6 := (abs_le.1 h4).1
      have h7 : (0 : ℝ) ≤ c := c.2
      rw [hwi] at h6
      linarith [le_abs_self R₂, abs_nonneg R₁]))
    have b1 := arg_mem (hsub q₁ (hint _ _ _ q₁ hw₁ h12.le hz₁.symm (hGm hwH)).2 (show 0 < (G w).im from hGm hwH).le).1
    have b2 := arg_mem (hsub r₁ (hint _ _ _ r₁ hv₁ (h12.le.trans h2s) hy₁ hwH).2 (show 0 < w.im from hwH).le).1
    have h1 := hj w hwH
    have h2 := eq_of_near_turn h1 (by
      rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2, Real.pi_pos])
    linarith
  -- the limit at the second point
  have hNB := nhds_H_neBot hv₂.1
  have hHs : H ⊆ {z : ℂ | 0 ≤ z.im} := fun z (hz : 0 < z.im) => hz.le
  have hGt : Tendsto G (𝓝[H] y₂) (𝓝 (G y₂)) := (hGc y₂ hv₂.1).tendsto.mono_left (nhdsWithin_mono _ hHs)
  have l1 : Tendsto (fun w => Lam e (t₂ + c) (y₁, w)) (𝓝[H] y₂) (𝓝 (Lam e (t₂ + c) (y₁, y₂))) := by
    refine (hL.cont _ hp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
    · filter_upwards [self_mem_nhdsWithin] with w hw using (hint _ _ _ r₁ hv₁ (h12.le.trans h2s) hy₁ hw).1
  have l2 : Tendsto (fun w => Lam e t₂ (G y₁, G w)) (𝓝[H] y₂) (𝓝 (Lam e t₂ (G y₁, G y₂))) := by
    refine (hL'.cont _ hp').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact tendsto_const_nhds.prodMk_nhds hGt
    · filter_upwards [self_mem_nhdsWithin] with w hw using (hint _ _ _ q₁ hw₁ h12.le hz₁.symm (hGm hw)).1
  have hn₂ : y₂ ≠ y₁ := fun h0 => hnt (by rw [← hy₁, ← hy₂, h0])
  have hn₂' : G y₂ ≠ G y₁ := fun h0 => hnt (by rw [hz₁, hz₂]; exact (congrArg _ h0).symm)
  have l3 : Tendsto (fun w => (G w - G y₁).arg) (𝓝[H] y₂) (𝓝 (G y₂ - G y₁).arg) := by
    refine (contOn_arg _ (hsub q₁ hn₂' hw₂.1)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hGt.sub_const _, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hsub q₁ (hint _ _ _ q₁ hw₁ h12.le hz₁.symm (hGm hw)).2 (show 0 < (G w).im from hGm hw).le
  have l4 : Tendsto (fun w => (w - y₁).arg) (𝓝[H] y₂) (𝓝 (y₂ - y₁).arg) := by
    refine (contOn_arg _ (hsub r₁ hn₂ hv₂.1)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).sub_const _, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hsub r₁ (hint _ _ _ r₁ hv₁ (h12.le.trans h2s) hy₁ hw).2 (show 0 < w.im from hw).le
  have l5 := tendsto_nhds_unique ((l1.sub l2).congr' (by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have := hj w hw
    rw [this, hj0, add_zero])) (l3.sub l4)
  have key' : Lam e t₂ (G y₁, G y₂) = arc e t₁ t₂ - (G y₂ - G y₁).arg := key
  linarith

end IGBlueprint.Lib.N29_7Fin
