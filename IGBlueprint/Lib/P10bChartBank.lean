import IGBlueprint.Lib.P10bChartDeep

/-! # The difference of the exterior means for a general seed

The mean of the image ray, read in the chart, differs from the mean of the ray by the chart
correction up to a function which is harmonic off the trace and tends to zero at the trace,
also along converging times. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.P10bChart
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

/-- The angle of the normalized quotient at a time converging along a family of hulls. -/
theorem qq_tendsto {K : ℕ → Set ℂ} {K₀ : Set ℂ} (hK : ∀ n, Hull (K n)) (h₀ : Hull K₀) (hc : HConv K K₀)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun n => qq (K n) (u n)) atTop (𝓝 (qq K₀ w)) := by
  have l₀ := logD_spec h₀.denQ_props
  have ln := fun n => logD_spec (hK n).denQ_props
  exact log_tendsto (p := fun n => denQ (K n)) (ℓ := fun n => qq (K n)) (p₀ := denQ K₀) (ℓ₀ := qq K₀)
    (denQ_tendsto hK h₀ hc) (fun n => (hK n).denQ_props.1.continuousOn) (fun n => (ln n).1.continuousOn)
    l₀.1.continuousOn (fun n => (ln n).2.1) l₀.2.1 (fun n => (ln n).2.2) l₀.2.2 hw hu

/-- The primitive of the chart rotation is harmonic. -/
theorem ell_harmonic {V : Set ℂ} {d : ℂ → ℂ} {ℓ : ℂ → ℝ} (hV : IsOpen V) (hd : DifferentiableOn ℂ d V)
    (hℓc : ContinuousOn ℓ V) (hℓ : ∀ w ∈ V, ArgOf (ℓ w) (d w)) {w₀ : ℂ} (hw₀ : w₀ ∈ V) :
    InnerProductSpace.HarmonicAt ℓ w₀ := by
  have hd0 := (hℓ w₀ hw₀).1
  have hcont : ContinuousAt (fun w => d w / d w₀) w₀ :=
    (hd.continuousOn.continuousAt (hV.mem_nhds hw₀)).div_const _
  have h1 : ∀ᶠ w in 𝓝 w₀, ‖d w / d w₀ - 1‖ < 1 := by
    have h2 := Metric.continuousAt_iff'.1 hcont 1 one_pos
    refine h2.mono fun w hw => ?_
    rwa [dist_eq_norm,div_self hd0] at hw
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 (hV.mem_nhds hw₀))
  have hs : ∀ w ∈ ball w₀ r, d w / d w₀ ∈ Complex.slitPlane := fun w hw => by
    have := Complex.mem_slitPlane_of_norm_lt_one (hb hw).1
    rwa [add_sub_cancel] at this
  set l : ℂ → ℂ := fun w => Complex.log (d w / d w₀) with hl
  have hld : DifferentiableOn ℂ l (ball w₀ r) :=
    ((hd.mono fun w hw => (hb hw).2).div_const _).clog hs
  have hexp : ∀ w ∈ ball w₀ r, Complex.exp (((ℓ w - ℓ w₀ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((l w).im * Complex.I) := fun w hw => by
    have e1 : ∀ v ∈ V, Complex.exp ((ℓ v : ℂ) * Complex.I) = d v / (‖d v‖ : ℂ) := fun v hv => by
      rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hℓ v hv).1)),mul_comm]
      exact (hℓ v hv).2.symm
    have hne : d w / d w₀ ≠ 0 := Complex.slitPlane_ne_zero (hs w hw)
    have e2 : Complex.exp ((l w).im * Complex.I) = (d w / d w₀) / (‖d w / d w₀‖ : ℂ) := by
      rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)),mul_comm]
      have h3 := Complex.norm_mul_exp_arg_mul_I (d w / d w₀)
      rw [hl]
      simp only [Complex.log_im]
      exact h3
    rw [e2]
    push_cast
    rw [sub_mul,Complex.exp_sub,e1 w (hb hw).2,e1 w₀ hw₀,norm_div]
    have n1 : (‖d w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hℓ w (hb hw).2).1)
    have n2 : (‖d w₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hd0)
    push_cast
    field_simp
  have heq : EqOn (fun w => (((ℓ w - ℓ w₀ : ℝ)) : ℂ) * Complex.I) (fun w => ((l w).im : ℂ) * Complex.I)
      (ball w₀ r) := by
    refine eqOn_of_exp (convex_ball w₀ r).isPreconnected ?_ ?_ hexp (mem_ball_self hr) ?_
    · exact (Complex.continuous_ofReal.comp_continuousOn
        ((hℓc.mono fun w hw => (hb hw).2).sub continuousOn_const)).mul continuousOn_const
    · exact (Complex.continuous_ofReal.comp_continuousOn
        (Complex.continuous_im.comp_continuousOn hld.continuousOn)).mul continuousOn_const
    · simp [hl,div_self hd0]
  have h3 : InnerProductSpace.HarmonicAt (fun w => (l w).im) w₀ :=
    (hld.analyticAt (ball_mem_nhds w₀ hr)).harmonicAt_im
  have h4 := h3.add (InnerProductSpace.harmonicAt_const (ℓ w₀) (x := w₀))
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h4
  filter_upwards [ball_mem_nhds w₀ hr] with w hw
  have h5 := mul_right_cancel₀ Complex.I_ne_zero (heq hw)
  rw [Complex.ofReal_inj] at h5
  show (l w).im + ℓ w₀ = ℓ w
  linarith

section
variable {U V : Set ℂ} {f g : ℂ → ℂ} {a ℓ : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
  (S : Setup U V f g a C O h C' O' h') {e : PlaneRay} {T : ℝ} (m : Emb f C C' e T)
  (hℓc : ContinuousOn ℓ V) (hℓ0 : ℓ 0 = a 0) (hℓa : ∀ w ∈ V, ArgOf (ℓ w) (dslope g 0 w))
include S m hℓc hℓ0 hℓa

/-- The defect of the angles vanishes along the whole ray. -/
theorem Phi_zero {s : ℝ} (hs : s ≤ T) {ζ : ℂ} (hζ : ζ ∈ N24_3Fin.S h) :
    Phi f a ℓ h (e.trace s) ζ = 0 := by
  have c := S.c
  have hh := S.cl.pos
  set ζ₀ : ℂ := (h/4 : ℝ) * Complex.I with hζ₀
  have hζ₀S : ζ₀ ∈ N24_3Fin.S h := by
    refine ⟨?_,?_⟩ <;> simp [hζ₀] <;> linarith
  have hζ₀T : ζ₀ ∈ N24_3Fin.T (h/2) := by
    show |ζ₀.im| < h/2
    rw [abs_lt]; simp [hζ₀]; constructor <;> linarith
  -- constancy in the point
  have hpt : ∀ s ≤ T, ∀ ζ ∈ N24_3Fin.S h,
      Phi f a ℓ h (e.trace s) ζ = Phi f a ℓ h (e.trace s) ζ₀ := by
    intro s hs ζ hζ
    have hK := m.hull hs
    have hKC := m.sC hs
    have hKU : e.trace s ⊆ U := hKC.trans S.cl.level.sub
    have hK' := S.c.hull hK hKU
    have sp := Lam_spec S.c S.cl hK hKC (a := a)
    have hzU : MapsTo (fun ζ => F (e.trace s) (E ζ)) (N24_3Fin.S h) U := fun w hw =>
      S.cl.memU hK hKC (E_mem hw)
    have hEm : MapsTo E (N24_3Fin.S h) (ball (0:ℂ) 1) := fun w hw => ball_of_punc (punc_of_S hw)
    have hLm : MapsTo (fun ζ => E (Lam f a h (e.trace s) ζ)) (N24_3Fin.S h) (ball (0:ℂ) 1) := fun w hw => by
      show E (Lam f a h (e.trace s) w) ∈ ball (0:ℂ) 1
      rw [sp.exp w hw]
      exact ball_of_punc (LL_mem S.c S.cl hK hKC (E_mem hw))
    have hLc : ContinuousOn (Lam f a h (e.trace s)) (N24_3Fin.S h) := sp.diff.continuousOn.mono S_sub_T
    have hfz : ContinuousOn (fun ζ => f (F (e.trace s) (E ζ))) (N24_3Fin.S h) :=
      S.c.fd.continuousOn.comp (hK.F_diff.continuousOn.comp E_cont.continuousOn fun w hw => punc_of_S hw) hzU
    have hΦc : ContinuousOn (Phi f a ℓ h (e.trace s)) (N24_3Fin.S h) := by
      have c1 := Complex.continuous_im.comp_continuousOn
        ((logD_spec hK.denQ_props).1.continuousOn.comp E_cont.continuousOn hEm)
      have c2 := Complex.continuous_im.comp_continuousOn
        ((logD_spec hK'.denQ_props).1.continuousOn.comp (E_cont.comp_continuousOn hLc) hLm)
      have c3 := hℓc.comp hfz fun w hw => S.c.fmem (hzU hw)
      have c4 := Complex.continuous_re.comp_continuousOn (hLc.sub continuousOn_id)
      exact ((c1.sub c2).add c3).sub c4
    have hexp : ∀ w ∈ N24_3Fin.S h, Complex.exp ((Phi f a ℓ h (e.trace s) w : ℂ) * Complex.I) = 1 :=
      fun w hw => by
        obtain ⟨n,hn⟩ := Phi_int S.c S.cl hℓa hK hKC hw
        rw [hn]
        push_cast
        exact Complex.exp_int_mul_two_pi_mul_I n ▸ by rw [mul_assoc]
    have h1 := eqOn_of_exp (S := N24_3Fin.S h) (a := fun w => (Phi f a ℓ h (e.trace s) w : ℂ) * Complex.I)
      (b := fun _ => (Phi f a ℓ h (e.trace s) ζ₀ : ℂ) * Complex.I) (convex_S h).isPreconnected
      ((Complex.continuous_ofReal.comp_continuousOn hΦc).mul continuousOn_const) continuousOn_const
      (fun w hw => (hexp w hw).trans (hexp ζ₀ hζ₀S).symm) hζ₀S rfl hζ
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
  -- continuity in time
  have hcont : ContinuousOn (fun s => Phi f a ℓ h (e.trace s) ζ₀) (Iic T) := by
    intro s₀ hs₀
    refine tendsto_of_seq_tendsto fun v hv => ?_
    obtain ⟨hv1,hv2⟩ := tendsto_nhdsWithin_iff.1 hv
    set u : ℕ → ℝ := fun n => min (v n) T with hu
    have huT : ∀ n, u n ≤ T := fun n => min_le_right _ _
    have hut : Tendsto u atTop (𝓝 s₀) := by
      have := hv1.min (tendsto_const_nhds (x := T))
      rwa [min_eq_left hs₀] at this
    have key : Tendsto (fun n => Phi f a ℓ h (e.trace (u n)) ζ₀) atTop
        (𝓝 (Phi f a ℓ h (e.trace s₀) ζ₀)) := by
      have hKn : ∀ n, Hull (e.trace (u n)) := fun n => m.hull (huT n)
      have hKC : ∀ n, e.trace (u n) ⊆ C := fun n => m.sC (huT n)
      have h₀ := m.hull hs₀
      have h₀C := m.sC hs₀
      have hHC := hconv_trace m.geo hs₀ huT hut
      have hKU : e.trace s₀ ⊆ U := h₀C.trans S.cl.level.sub
      have hx : E ζ₀ ∈ (puncDisc : Set ℂ) := punc_of_S hζ₀S
      have sp := Lam_spec S.c S.cl h₀ h₀C (a := a)
      have hz : F (e.trace s₀) (E ζ₀) ∈ U := S.cl.memU h₀ h₀C (E_mem hζ₀S)
      have t1 := qq_tendsto hKn h₀ hHC (ball_of_punc hx) (u := fun _ => E ζ₀) tendsto_const_nhds
      have t2 := Lam_full S.c S.cl hKn hKC h₀ h₀C hHC (a := a) hζ₀T (z := fun _ => ζ₀) tendsto_const_nhds
      have hK'n := fun n => S.c.hull (hKn n) ((hKC n).trans S.cl.level.sub)
      have hK'0 := S.c.hull h₀ hKU
      have hHC' := image_hconv S.c S.cl hKC h₀C hHC
      have hLm : E (Lam f a h (e.trace s₀) ζ₀) ∈ ball (0:ℂ) 1 := by
        rw [sp.exp ζ₀ hζ₀S]
        exact ball_of_punc (LL_mem S.c S.cl h₀ h₀C (E_mem hζ₀S))
      have t3 := qq_tendsto hK'n hK'0 hHC' hLm ((E_cont.tendsto _).comp t2)
      have t4 := F_tendsto hKn h₀ hHC hx (u := fun _ => E ζ₀) tendsto_const_nhds
      have t5 := (S.c.fd.continuousOn.continuousAt (S.c.oU.mem_nhds hz)).tendsto.comp t4
      have t6 := (hℓc.continuousAt (S.c.oV.mem_nhds (S.c.fmem hz))).tendsto.comp t5
      have t7 := (Complex.continuous_re.tendsto _).comp (t2.sub_const ζ₀)
      exact ((((Complex.continuous_im.tendsto _).comp t1).sub
        ((Complex.continuous_im.tendsto _).comp t3)).add t6).sub t7
    refine key.congr' ?_
    filter_upwards [hv2] with n hn
    simp only [hu,Function.comp,min_eq_left (mem_Iic.1 hn)]
  have hexp : ∀ s ∈ Iic T, Complex.exp ((Phi f a ℓ h (e.trace s) ζ₀ : ℂ) * Complex.I) = 1 := fun s hs => by
    obtain ⟨n,hn⟩ := Phi_int S.c S.cl hℓa (m.hull hs) (m.sC hs) hζ₀S
    rw [hn]
    push_cast
    exact Complex.exp_int_mul_two_pi_mul_I n ▸ by rw [mul_assoc]
  obtain ⟨s₁,hs₁0,hs₁T⟩ := ((Phi_deep S.c S.cl hℓc hℓ0 hℓa).and (eventually_le_atBot T)).exists
  have h0 : Phi f a ℓ h (e.trace s₁) ζ₀ = 0 :=
    hs₁0 _ (m.hull hs₁T) (m.sC hs₁T) (capOf_trace m.geo hs₁T) ζ₀ hζ₀S
  have h1 := eqOn_of_exp (S := Iic T) (a := fun s => (Phi f a ℓ h (e.trace s) ζ₀ : ℂ) * Complex.I)
    (b := fun _ => (0:ℂ)) isPreconnected_Iic
    ((Complex.continuous_ofReal.comp_continuousOn hcont).mul continuousOn_const) continuousOn_const
    (fun s hs => by rw [Complex.exp_zero]; exact hexp s hs) (mem_Iic.2 hs₁T)
    (by simp [h0]) (mem_Iic.2 hs)
  have h2 : (Phi f a ℓ h (e.trace s) ζ₀ : ℂ) = 0 :=
    (mul_eq_zero.1 h1).resolve_right Complex.I_ne_zero
  rw [hpt s hs ζ hζ]
  exact_mod_cast h2

omit m hℓc hℓ0 hℓa in
/-- The modulus of the normalized quotient through the chart. -/
theorem qq_re_eq {K : Set ℂ} (hK : Hull K) (hKC : K ⊆ C) {ζ : ℂ} (hζ : ζ ∈ N24_3Fin.S h) :
    (qq (f '' K) (E (Lam f a h K ζ))).re - (qq K (E ζ)).re = capOf (f '' K) - capOf K +
      Real.log ‖dslope g 0 (f (F K (E ζ)))‖ + (Lam f a h K ζ - ζ).im := by
  have hKU : K ⊆ U := hKC.trans S.cl.level.sub
  have hx := punc_of_S hζ
  have hz : F K (E ζ) ∈ U := S.cl.memU hK hKC (E_mem hζ)
  obtain ⟨h1,h2,h3,h4,h5⟩ := point_data S.c hK hKU hx hz
  have hK' := S.c.hull hK hKU
  have hL : E (Lam f a h K ζ) = LL f K (E ζ) := (Lam_spec S.c S.cl hK hKC).exp ζ hζ
  have key : ∀ (M : Set ℂ) (hM : Hull M) (w : ℂ), w ∈ (puncDisc : Set ℂ) →
      (qq M w).re = capOf M - Real.log ‖F M w‖ - Real.log ‖w‖ := by
    intro M hM w hw
    have hw0 : w ≠ 0 := (mem_punc.1 hw).2
    have e2 : Complex.exp (qq M w) = denQ M w := (logD_spec hM.denQ_props).2.2 w (ball_of_punc hw)
    have e3 : denQ M w = (Real.exp (capOf M) : ℂ) * ((F M w)⁻¹ / w) := by
      rw [denQ,dslope_of_ne _ hw0,slope_def_field,hM.R_zero,sub_zero,sub_zero,hM.R_eq hw]
    have n1 : ‖F M w‖ ≠ 0 := norm_ne_zero_iff.2 (hM.F_ne hw)
    have n2 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
    have e4 := congrArg norm (e2.trans e3)
    rw [Complex.norm_exp,norm_mul,norm_div,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le] at e4
    have e5 := congrArg Real.log e4
    rw [Real.log_exp,Real.log_mul (Real.exp_pos _).ne' (div_ne_zero (inv_ne_zero n1) n2),Real.log_exp,
      Real.log_div (inv_ne_zero n1) n2,Real.log_inv] at e5
    rw [e5]; ring
  have hdq : dslope g 0 (f (F K (E ζ))) = F K (E ζ) / f (F K (E ζ)) := by
    rw [dslope_of_ne _ h5,slope_def_field,S.c.g0,sub_zero,sub_zero,S.c.gf hz]
  have n1 : ‖E ζ‖ = Real.exp (-ζ.im) := norm_E ζ
  have n2 : ‖LL f K (E ζ)‖ = Real.exp (-(Lam f a h K ζ).im) := by rw [← hL,norm_E]
  rw [hL,key K hK _ hx,key _ hK' _ h2,h3,hdq,norm_div,
    Real.log_div (norm_ne_zero_iff.2 h4) (norm_ne_zero_iff.2 h5),n1,n2,Real.log_exp,Real.log_exp,
    Complex.sub_im]
  ring

/-- The difference of the means with the chart correction. -/
def DC (f g : ℂ → ℂ) (a ℓ : ℂ → ℝ) (h : ℝ) (e : PlaneRay) (T : ℝ) (p : Seed) (s : ℝ) (z : ℂ) : ℝ :=
  DM f a h e T p s z + p.A*ℓ (f z) + p.b*Real.log ‖dslope g 0 (f z)‖

omit hℓ0 in
theorem DC_harmonic (p : Seed) {s : ℝ} (hs : s ≤ T) :
    Harmonic (ext (e.trace s) ∩ U) (DC f g a ℓ h e T p s) := fun z hz => by
  have hK := m.hull hs
  have hzV := S.c.fmem hz.2
  have h1 := extMean_harmonic_gen (geo_img S m) (clk_le S m hs) p (f z) (by
    rw [img_trace S m hs]; exact (S.c.ext_iff hK (S.cl.KU (m.sC hs)) hz.2).2 hz.1)
  have hfa := S.c.fd.analyticAt (S.c.oU.mem_nhds hz.2)
  have h2 := N4_1.harmonicAt_comp h1 hfa
  have h3 := extMean_harmonic_gen m.geo hs p z hz.1
  have h4 := N4_1.harmonicAt_comp (N4_1.harmonicOnNhd_lift S.c.oV S.c.gd ⟨S.c.acont,S.c.arg⟩ (f z) hzV) hfa
  have h0V : (0:ℂ) ∈ V := S.c.f0 ▸ S.c.fmem S.c.zU
  have hd : DifferentiableOn ℂ (dslope g 0) V :=
    (Complex.differentiableOn_dslope (S.c.oV.mem_nhds h0V)).2 S.c.gd
  have h5 := N4_1.harmonicAt_comp (ell_harmonic S.c.oV hd hℓc hℓa hzV) hfa
  have h6 : InnerProductSpace.HarmonicAt (fun w => Real.log ‖dslope g 0 w‖) (f z) :=
    (hd.analyticAt (S.c.oV.mem_nhds hzV)).harmonicAt_log_norm (hℓa _ hzV).1
  have h7 := N4_1.harmonicAt_comp h6 hfa
  exact (((h2.sub h3).add (N21_3.harmonicAt_const_mul h4 p.σ)).add
    (N21_3.harmonicAt_const_mul h5 p.A)).add (N21_3.harmonicAt_const_mul h7 p.b)

/-- The difference of the means is explicit in the lifts. -/
theorem DC_eq (p : Seed) (hq0 : 0 < p.q) {s : ℝ} (hs : s ≤ T) {z : ℂ} (hz : z ∈ ext (e.trace s)) (hzU : z ∈ U)
    {ζ : ℂ} (hζ : ζ ∈ N24_3Fin.S h) (he : E ζ = J (e.trace s) z) :
    let K := e.trace s
    let L := Lam f a h K
    let r := fun w : ℝ => (1 - E (L ζ - L w)).arg - (1 - E (ζ - w)).arg - ((L ζ - L w).re - (ζ - w).re)/2
    DC f g a ℓ h e T p s z = -(2/Real.sqrt p.q)*r (-e.U s) - p.ρ/Real.sqrt p.q*r (-e.V s) +
      p.σ*(kap f a K (F K (E ζ)) - (L ζ - ζ).re) - p.b*(L ζ - ζ).im := by
  intro K L r
  have hK := m.hull hs
  have hKC := m.sC hs
  have hzF : F K (E ζ) = z := by rw [he]; exact hK.F_J hz
  have hz' : f z ∈ ext (f '' K) := (S.c.ext_iff hK (S.cl.KU hKC) hzU).2 hz
  have hJ' : J (f '' K) (f z) = E (L ζ) := by
    rw [(Lam_spec S.c S.cl hK hKC).exp ζ hζ,LL,hzF]
  have hL : ∀ x : ℝ, L x = ell f a h K x := fun x => Lam_ofReal S.c S.cl hK hKC x
  have hU := img_U S m hs
  have hV := img_V (f := f) (a := a) (h := h) (e := e) (T := T) (clk f e s)
  rw [back_clk S m hs] at hV
  have hΦ := Phi_zero S m hℓc hℓ0 hℓa hs hζ
  have hre := qq_re_eq S hK hKC hζ
  have hcap : capOf K = s := capOf_trace m.geo hs
  have hcap' : capOf (f '' K) = clk f e s := by
    rw [← img_trace S m hs]
    exact capOf_trace (geo_img S m) (clk_le S m hs)
  unfold Phi at hΦ
  rw [hzF] at hΦ hre
  rw [hcap,hcap'] at hre
  unfold DC DM
  rw [extMean_gen m.geo hs p hz,extMean_gen (geo_img S m) (clk_le S m hs) p (by rw [img_trace S m hs]; exact hz'),
    img_trace S m hs,hJ',hU,hV,← he]
  have e1 : ∀ x : ℝ, E ζ * cis x = E (ζ - (-x : ℝ)) := fun x => by
    rw [cis_eq_E,← E_add]; congr 1; push_cast; ring
  have e2 : ∀ x : ℝ, E (L ζ) * cis (-ell f a h K x) = E (L ζ - L x) := fun x => by
    rw [cis_eq_E,← E_add,hL]; congr 1; push_cast; ring
  rw [e1,e1,e2,e2]
  have h3 : kap f a K (F K (E ζ)) = turn (f '' K) (f z) - turn K z + a (f z) := by rw [hzF]; rfl
  rw [h3]
  have h4 : (1 + p.ρ/2)/Real.sqrt p.q = p.σ + p.A := by
    have hq : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hq0).ne'
    have hπ := Real.pi_ne_zero
    have e1 : p.r = (p.ρ+2)*(π/Real.sqrt p.q) := rfl
    unfold Seed.A
    rw [e1,fullTurn]
    field_simp
    ring
  have hq : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hq0).ne'
  have hw : (L ζ - ζ).re = (qq K (E ζ)).im - (qq (f '' K) (E (L ζ))).im + ℓ (f z) := by
    change (Lam f a h K ζ - ζ).re = (qq K (E ζ)).im - (qq (f '' K) (E (Lam f a h K ζ))).im + ℓ (f z)
    linarith
  have hm : (L ζ - ζ).im = (qq (f '' K) (E (L ζ))).re - (qq K (E ζ)).re - (clk f e s - s) -
      Real.log ‖dslope g 0 (f z)‖ := by
    change (Lam f a h K ζ - ζ).im = (qq (f '' K) (E (Lam f a h K ζ))).re - (qq K (E ζ)).re - (clk f e s - s) -
      Real.log ‖dslope g 0 (f z)‖
    linarith
  have hA : p.A = (1 + p.ρ/2)/Real.sqrt p.q - p.σ := by rw [h4]; ring
  rw [hm,hA]
  have hr : ∀ x : ℝ, r (-x) = (1 - E (L ζ - L (-x : ℝ))).arg - (1 - E (ζ - (-x : ℝ))).arg -
      ((L ζ - ζ).re - ((L (-x : ℝ)).re + x))/2 := fun x => by
    simp only [r,Complex.sub_re,Complex.ofReal_re]
    ring
  rw [hr,hr,hw]
  simp only [hL,Complex.ofReal_re]
  field_simp
  ring

/-- **The difference of the means vanishes at the trace.** -/
theorem DC_tendsto (p : Seed) (hq0 : 0 < p.q) {s₀ : ℝ} (hs₀ : s₀ ≤ T) {u : ℕ → ℝ} (hu : ∀ n, u n ≤ T)
    (hlim : Tendsto u atTop (𝓝 s₀)) {z : ℕ → ℂ} (hz : ∀ n, z n ∈ ext (e.trace (u n))) (hzU : ∀ n, z n ∈ U)
    (h1 : Tendsto (fun n => ‖J (e.trace (u n)) (z n)‖) atTop (𝓝 1)) :
    Tendsto (fun n => DC f g a ℓ h e T p (u n) (z n)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hlt : ∀ n, 0 < ‖J (e.trace (u n)) (z n)‖ ∧ ‖J (e.trace (u n)) (z n)‖ < 1 := fun n =>
    ⟨norm_pos_iff.2 ((m.hull (hu n)).J_mem (hz n)).2,by simpa using ((m.hull (hu n)).J_mem (hz n)).1⟩
  set ζ : ℕ → ℂ := fun n => (J (e.trace (u n)) (z n)).arg - Complex.I*Real.log ‖J (e.trace (u n)) (z n)‖ with hζ
  have hE : ∀ n, E (ζ n) = J (e.trace (u n)) (z n) := fun n => by
    have h2 : ζ n*Complex.I = Complex.log (J (e.trace (u n)) (z n)) := by
      show _ = ((Real.log _ : ℝ) : ℂ) + ((Complex.arg _ : ℝ) : ℂ)*Complex.I
      simp only [hζ]
      linear_combination -(Real.log ‖J (e.trace (u n)) (z n)‖ : ℂ)*Complex.I_mul_I
    rw [E,h2,Complex.exp_log (norm_pos_iff.1 (hlt n).1)]
  have him : ∀ n, (ζ n).im = -Real.log ‖J (e.trace (u n)) (z n)‖ := fun n => by simp [hζ]
  have hre : ∀ n, (ζ n).re = (J (e.trace (u n)) (z n)).arg := fun n => by simp [hζ]
  have him0 : Tendsto (fun n => (ζ n).im) atTop (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).neg
    rw [Real.log_one,neg_zero] at this
    exact this.congr fun n => (him n).symm
  have hin : ∀ᶠ n in atTop, ζ n ∈ N24_3Fin.S (h/2) := by
    filter_upwards [him0.eventually (gt_mem_nhds (half_pos S.cl.pos))] with n hn
    exact ⟨by rw [him]; exact neg_pos.2 (Real.log_neg (hlt n).1 (hlt n).2),hn⟩
  -- compactness of the angles
  have hc : IsCompact (Icc (-π) π ×ˢ Icc (0 : ℝ) fullTurn) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨x,X⟩,-,ψ,hψ,hxX⟩ := hc.tendsto_subseq (x := fun n => ((ζ (ns n)).re,e.X (u (ns n)))) (fun n =>
    ⟨by rw [hre]; exact ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩,(m.geo.2.2.2 _ (hu _)).1⟩)
  rw [nhds_prod_eq] at hxX
  have hx : Tendsto (fun n => (ζ (ns (ψ n))).re) atTop (𝓝 x) := hxX.fst
  have hX : Tendsto (fun n => e.X (u (ns (ψ n)))) atTop (𝓝 X) := hxX.snd
  have hN : Tendsto (fun n => ns (ψ n)) atTop atTop := hns.comp hψ.tendsto_atTop
  obtain ⟨N,hN'⟩ := (hN.eventually hin).exists_forall_of_atTop
  set φ : ℕ → ℕ := fun n => ns (ψ (n+N)) with hφ
  have hφt : Tendsto φ atTop atTop := hN.comp (tendsto_add_atTop_nat N)
  refine ⟨fun n => ψ (n+N),?_⟩
  show Tendsto (fun n => DC f g a ℓ h e T p (u (φ n)) (z (φ n))) atTop (𝓝 0)
  have hS : ∀ n, ζ (φ n) ∈ N24_3Fin.S (h/2) := fun n => hN' _ (Nat.le_add_left _ _)
  have hS' : ∀ n, ζ (φ n) ∈ N24_3Fin.S h := fun n => ⟨(hS n).1,(hS n).2.trans (half_lt_self S.cl.pos)⟩
  have hx' : Tendsto (fun n => (ζ (φ n)).re) atTop (𝓝 x) := hx.comp (tendsto_add_atTop_nat N)
  have hX' : Tendsto (fun n => e.X (u (φ n))) atTop (𝓝 X) := hX.comp (tendsto_add_atTop_nat N)
  have hζt : Tendsto (fun n => ζ (φ n)) atTop (𝓝 x) := by
    have h2 := ((Complex.continuous_ofReal.tendsto x).comp hx').add
      (((Complex.continuous_ofReal.tendsto 0).comp (him0.comp hφt)).mul_const Complex.I)
    simp only [Complex.ofReal_zero,zero_mul,add_zero] at h2
    exact h2.congr fun n => Complex.re_add_im _
  have hut := hlim.comp hφt
  have hUt : Tendsto (fun n => e.U (u (φ n))) atTop (𝓝 (e.U s₀)) :=
    (m.geo.2.1 s₀ hs₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hut,Eventually.of_forall fun n => hu _⟩)
  have hVt : Tendsto (fun n => -e.V (u (φ n))) atTop (𝓝 (-(e.U s₀ + X))) := (hUt.add hX').neg
  have hKn : ∀ n, Hull (e.trace (u (φ n))) := fun n => m.hull (hu _)
  have hKC : ∀ n, e.trace (u (φ n)) ⊆ C := fun n => m.sC (hu _)
  have hHC := hconv_trace m.geo hs₀ (fun n => hu (φ n)) hut
  have l₀ := Lam_spec S.c S.cl (m.hull hs₀) (m.sC hs₀) (a := a)
  have ln := fun n => Lam_spec S.c S.cl (hKn n) (hKC n) (a := a)
  have hh := half_pos S.cl.pos
  -- the lifts on a smaller strip
  have hsm : N24_3Fin.T (h/2) ⊆ N24_3Fin.T h := fun ζ hζ => T_half S.cl.pos hζ
  have hkap := kap_lift_tendsto S.c S.cl hKn hKC (m.hull hs₀) (m.sC hs₀) hHC hζt hS' (a := a)
  have himL : Tendsto (fun n => (Lam f a h (e.trace (u (φ n))) (ζ (φ n)) - ζ (φ n)).im) atTop (𝓝 0) := by
    have t1 := Lam_full S.c S.cl hKn hKC (m.hull hs₀) (m.sC hs₀) hHC (a := a)
      (ofReal_mem_T hh x) hζt
    have t2 := (Complex.continuous_im.tendsto _).comp (t1.sub hζt)
    rwa [Complex.sub_im,l₀.real x,Complex.ofReal_im,sub_zero] at t2
  have key := fun (y : ℝ) (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝 y)) =>
    arg_tendsto (G := fun n => Lam f a h (e.trace (u (φ n)))) (G₀ := Lam f a h (e.trace s₀)) (ℓ := ell f a h (e.trace s₀))
      (fun n => (ln n).diff.mono hsm) (l₀.diff.mono hsm) (Lam_tlu S.c S.cl hKn hKC (m.hull hs₀) (m.sC hs₀) hHC) hh
      (fun n ζ hζ => (ln n).per ζ (hsm hζ)) (Lam_ofReal S.c S.cl (m.hull hs₀) (m.sC hs₀))
      (ell_strictMono S.c S.cl (m.hull hs₀) (m.sC hs₀)) (ell_add S.c S.cl (m.hull hs₀) (m.sC hs₀)) l₀.dpos
      (fun n => (ln n).real) (fun n ζ hζ => (ln n).upper ζ ⟨hζ.1,hζ.2.trans (half_lt_self S.cl.pos)⟩) (y := y) hζt hS hw
  have h2 := ((((key _ _ hUt.neg).const_mul (-(2/Real.sqrt p.q))).sub ((key _ _ hVt).const_mul (p.ρ/Real.sqrt p.q))).add
    (hkap.const_mul p.σ)).sub (himL.const_mul p.b)
  simp only [mul_zero,sub_zero,add_zero] at h2
  exact h2.congr fun n => (DC_eq S m hℓc hℓ0 hℓa p hq0 (hu _) (hz _) (hzU _) (hS' n) (hE _)).symm

end

end IGBlueprint.PrintedIV.P10bChart
