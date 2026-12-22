import IGBlueprint.Lib.N24_3FinMean

/-! # Node 24.3: the mean of the image ray

`DM` is the difference between the exterior mean of the image ray, read in the chart, and the
image of the exterior mean. It is harmonic off the trace and tends to zero at the trace, also
along converging times (`DM_tendsto`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

theorem T_half {h : ℝ} (h0 : 0 < h) {ζ : ℂ} (hζ : ζ ∈ T (h/2)) : ζ ∈ T h :=
  lt_trans (show |ζ.im| < h/2 from hζ) (half_lt_self h0)

section Lam
variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch U V f g a) {C O : Set ℂ} {h : ℝ} (cl : Collar U C O h)
include c cl
variable {K : ℕ → Set ℂ} {K₀ : Set ℂ} (hK : ∀ n, Hull (K n)) (hKC : ∀ n, K n ⊆ C) (h₀ : Hull K₀) (h₀C : K₀ ⊆ C)
  (hc : HConv K K₀)
include hK hKC h₀ h₀C hc

theorem Lam_full {ζ : ℂ} (hζ : ζ ∈ T (h/2)) {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 ζ)) :
    Tendsto (fun n => Lam f a h (K n) (z n)) atTop (𝓝 (Lam f a h K₀ ζ)) := by
  have h1 : |ζ.im| < h/2 := hζ
  rcases le_total 0 ζ.im with h2 | h2
  · exact Lam_tendsto c cl hK hKC h₀ h₀C hc h2 ((le_abs_self _).trans_lt h1) hz
  · have h3 := Lam_tendsto c cl hK hKC h₀ h₀C hc (ζ := conj ζ) (by simpa using h2)
      (by rw [Complex.conj_im]; exact (neg_le_abs _).trans_lt h1) ((Complex.continuous_conj.tendsto ζ).comp hz) (a := a)
    have h4 := (Complex.continuous_conj.tendsto _).comp h3
    have hT := T_half cl.pos hζ
    rw [(Lam_spec c cl h₀ h₀C).symm ζ hT,Complex.conj_conj] at h4
    refine h4.congr' ?_
    filter_upwards [hz.eventually ((isOpen_T h).mem_nhds hT)] with n hn
    show conj (Lam f a h (K n) (conj (z n))) = _
    rw [(Lam_spec c cl (hK n) (hKC n)).symm _ hn,Complex.conj_conj]

theorem Lam_tlu : TendstoLocallyUniformlyOn (fun n => Lam f a h (K n)) (Lam f a h K₀) atTop (T (h/2)) := by
  refine tlu_of_seq ((Lam_spec c cl h₀ h₀C).diff.continuousOn.mono fun ζ hζ => T_half cl.pos hζ) ?_
  intro φ hφ w hw u _ hu
  exact Lam_full c cl (fun n => hK (φ n)) (fun n => hKC (φ n)) h₀ h₀C (hconv_sub hc hφ.tendsto_atTop) hw hu

/-- The branch correction vanishes at the boundary. -/
theorem kap_lift_tendsto {x : ℝ} {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 x)) (hzS : ∀ n, z n ∈ S h) :
    Tendsto (fun n => kap f a (K n) (F (K n) (E (z n))) - (Lam f a h (K n) (z n) - z n).re) atTop (𝓝 0) := by
  have hh := half_pos cl.pos
  have hx := ofReal_mem_T hh x
  have hsub : T (h/2) ⊆ T h := fun ζ hζ => T_half cl.pos hζ
  have l₀ := Lam_spec c cl h₀ h₀C (a := a)
  have ln := fun n => Lam_spec c cl (hK n) (hKC n) (a := a)
  have hd := (Lam_tlu c cl hK hKC h₀ h₀C hc (a := a)).deriv
    (Eventually.of_forall fun n => (ln n).diff.mono hsub) (isOpen_T _)
  have hdc : ContinuousAt (deriv (Lam f a h K₀)) (x : ℂ) :=
    ((l₀.diff.mono hsub).deriv (isOpen_T _)).continuousOn.continuousAt ((isOpen_T _).mem_nhds hx)
  have hpos := (l₀.dpos x).1
  -- the derivatives have positive real part near the point
  obtain ⟨t,ht,ht'⟩ := (Metric.tendstoLocallyUniformlyOn_iff.1 hd) _ (half_pos hpos) x hx
  rw [(isOpen_T _).nhdsWithin_eq hx] at ht
  have hre : ∀ᶠ w in 𝓝 (x : ℂ), (deriv (Lam f a h K₀) x).re/2 < (deriv (Lam f a h K₀) w).re :=
    (Complex.continuous_re.continuousAt.comp hdc).eventually (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem ht hre) ((isOpen_T _).mem_nhds hx))
  have hdz : Tendsto (fun n => deriv (Lam f a h (K n)) (z n)) atTop (𝓝 (deriv (Lam f a h K₀) x)) :=
    hd.tendsto_comp hdc.continuousWithinAt hx (tendsto_nhdsWithin_iff.2 ⟨hz,hz.eventually ((isOpen_T _).mem_nhds hx)⟩)
  have h0 : (deriv (Lam f a h K₀) x).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hpos.le,(l₀.dpos x).2⟩
  have harg : Tendsto (fun n => -(deriv (Lam f a h (K n)) (z n)).arg) atTop (𝓝 0) := by
    have := (((Complex.continuousAt_arg (Or.inl hpos)).tendsto).comp hdz).neg
    rwa [h0,neg_zero] at this
  refine harg.congr' ?_
  filter_upwards [ht',hz.eventually (Metric.ball_mem_nhds _ hδ)] with n hn hzn
  obtain ⟨A,hA,hA1,hA2,hA3⟩ := (ln n).branch
  rw [hA3 _ (hzS n)]
  have hP : ∀ w ∈ ball (x : ℂ) δ, 0 < Real.cos (A w).im := by
    intro w hw
    have h1 : dist (deriv (Lam f a h K₀) w) (deriv (Lam f a h (K n)) w) < _ := hn w (hb hw).1.1
    rw [dist_eq_norm] at h1
    have h2 := (Complex.re_le_norm _).trans_lt h1
    have h3 : _ < (deriv (Lam f a h K₀) w).re := (hb hw).1.2
    rw [Complex.sub_re] at h2
    have h4 : 0 < (deriv (Lam f a h (K n)) w).re := by linarith
    rw [← hA1 w (hsub (hb hw).2),Complex.exp_re] at h4
    exact pos_of_mul_pos_right h4 (Real.exp_pos _).le
  have hcA : ContinuousOn (fun w => (A w).im) (ball (x : ℂ) δ) :=
    Complex.continuous_im.comp_continuousOn (hA.continuousOn.mono fun w hw => hsub (hb hw).2)
  have hpre := (convex_ball (x : ℂ) δ).isPreconnected.image _ hcA
  have hxb : (x : ℂ) ∈ ball (x : ℂ) δ := mem_ball_self hδ
  have hoc := hpre.ordConnected
  have hbd : |(A (z n)).im| < π/2 := by
    rw [abs_lt]
    by_contra hcon
    rw [not_and_or,not_lt,not_lt] at hcon
    have hx0 : (0 : ℝ) ∈ (fun w => (A w).im) '' ball (x : ℂ) δ := ⟨x,hxb,hA2 x⟩
    have hz0 : (A (z n)).im ∈ (fun w => (A w).im) '' ball (x : ℂ) δ := ⟨z n,hzn,rfl⟩
    rcases hcon with h1 | h1
    · obtain ⟨w,hw,hw'⟩ := hoc.out hz0 hx0 (show -(π/2) ∈ Icc _ _ from ⟨h1,by linarith [Real.pi_pos]⟩)
      have := hP w hw
      simp only at hw'
      rw [hw',Real.cos_neg,Real.cos_pi_div_two] at this
      exact lt_irrefl _ this
    · obtain ⟨w,hw,hw'⟩ := hoc.out hx0 hz0 (show π/2 ∈ Icc _ _ from ⟨by linarith [Real.pi_pos],h1⟩)
      have := hP w hw
      simp only at hw'
      rw [hw',Real.cos_pi_div_two] at this
      exact lt_irrefl _ this
  obtain ⟨h5,h6⟩ := abs_lt.1 hbd
  rw [← hA1 _ (S_sub_T (hzS n)),Complex.arg_exp,(toIocMod_eq_self _).2 ⟨by linarith,by linarith⟩]
  ring

end Lam

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
  (S : Setup U V f g a C O h C' O' h') {e : PlaneRay} {T : ℝ} (m : Emb f C C' e T)

def DM (f : ℂ → ℂ) (a : ℂ → ℝ) (h : ℝ) (e : PlaneRay) (T : ℝ) (p : Seed) (s : ℝ) (z : ℂ) : ℝ :=
  (imgRay f a h e T).extMean p (clk f e s) (f z) - e.extMean p s z + p.σ*a (f z)

include S m

theorem DM_harmonic {p : Seed} (hp : Flat p) {s : ℝ} (hs : s ≤ T) :
    Harmonic (ext (e.trace s) ∩ U) (DM f a h e T p s) := fun z hz => by
  have hK := m.hull hs
  have h1 := extMean_harmonic (geo_img S m) (clk_le S m hs) hp (f z) (by
    rw [img_trace S m hs]; exact (S.c.ext_iff hK (S.cl.KU (m.sC hs)) hz.2).2 hz.1)
  have hfa := S.c.fd.analyticAt (S.c.oU.mem_nhds hz.2)
  have h2 := N4_1.harmonicAt_comp h1 hfa
  have h3 := extMean_harmonic m.geo hs hp z hz.1
  have h4 := N4_1.harmonicAt_comp (N4_1.harmonicOnNhd_lift S.c.oV S.c.gd ⟨S.c.acont,S.c.arg⟩ (f z) (S.c.fmem hz.2)) hfa
  exact (h2.sub h3).add (N21_3.harmonicAt_const_mul h4 p.σ)

/-- The difference of the means is explicit in the lifts. -/
theorem DM_eq {p : Seed} (hp : Flat p) {s : ℝ} (hs : s ≤ T) {z : ℂ} (hz : z ∈ ext (e.trace s)) (hzU : z ∈ U)
    {ζ : ℂ} (hζ : ζ ∈ N24_3Fin.S h) (he : E ζ = J (e.trace s) z) :
    let K := e.trace s
    let L := Lam f a h K
    let r := fun w : ℝ => (1 - E (L ζ - L w)).arg - (1 - E (ζ - w)).arg - ((L ζ - L w).re - (ζ - w).re)/2
    DM f a h e T p s z = -(2/Real.sqrt p.q)*r (-e.U s) - p.ρ/Real.sqrt p.q*r (-e.V s) +
      p.σ*(kap f a K (F K (E ζ)) - (L ζ - ζ).re) := by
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
  unfold DM
  rw [extMean_eq m.geo hs hp hz,extMean_eq (geo_img S m) (clk_le S m hs) hp (by rw [img_trace S m hs]; exact hz'),
    img_trace S m hs,hJ',hU,hV]
  have e1 : ∀ x : ℝ, J K z * cis x = E (ζ - (-x : ℝ)) := fun x => by
    rw [← he,cis_eq_E,← E_add]; congr 1; push_cast; ring
  have e2 : ∀ x : ℝ, E (L ζ) * cis (-ell f a h K x) = E (L ζ - L x) := fun x => by
    rw [cis_eq_E,← E_add,hL]; congr 1; push_cast; ring
  rw [e1,e1,e2,e2]
  have h3 : kap f a K (F K (E ζ)) = turn (f '' K) (f z) - turn K z + a (f z) := by rw [hzF]; rfl
  rw [h3]
  have h4 := hp.s
  have hq : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hp.q).ne'
  simp only [r,hL,Complex.sub_re,Complex.ofReal_re]
  rw [← h4]
  field_simp
  ring

/-- **The difference of the means vanishes at the trace.** -/
theorem DM_tendsto {p : Seed} (hp : Flat p) {s₀ : ℝ} (hs₀ : s₀ ≤ T) {u : ℕ → ℝ} (hu : ∀ n, u n ≤ T)
    (hlim : Tendsto u atTop (𝓝 s₀)) {z : ℕ → ℂ} (hz : ∀ n, z n ∈ ext (e.trace (u n))) (hzU : ∀ n, z n ∈ U)
    (h1 : Tendsto (fun n => ‖J (e.trace (u n)) (z n)‖) atTop (𝓝 1)) :
    Tendsto (fun n => DM f a h e T p (u n) (z n)) atTop (𝓝 0) := by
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
  show Tendsto (fun n => DM f a h e T p (u (φ n)) (z (φ n))) atTop (𝓝 0)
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
  have key := fun (y : ℝ) (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝 y)) =>
    arg_tendsto (G := fun n => Lam f a h (e.trace (u (φ n)))) (G₀ := Lam f a h (e.trace s₀)) (ℓ := ell f a h (e.trace s₀))
      (fun n => (ln n).diff.mono hsm) (l₀.diff.mono hsm) (Lam_tlu S.c S.cl hKn hKC (m.hull hs₀) (m.sC hs₀) hHC) hh
      (fun n ζ hζ => (ln n).per ζ (hsm hζ)) (Lam_ofReal S.c S.cl (m.hull hs₀) (m.sC hs₀))
      (ell_strictMono S.c S.cl (m.hull hs₀) (m.sC hs₀)) (ell_add S.c S.cl (m.hull hs₀) (m.sC hs₀)) l₀.dpos
      (fun n => (ln n).real) (fun n ζ hζ => (ln n).upper ζ ⟨hζ.1,hζ.2.trans (half_lt_self S.cl.pos)⟩) (y := y) hζt hS hw
  have h2 := (((key _ _ hUt.neg).const_mul (-(2/Real.sqrt p.q))).sub ((key _ _ hVt).const_mul (p.ρ/Real.sqrt p.q))).add
    (hkap.const_mul p.σ)
  simp only [mul_zero,sub_zero,add_zero] at h2
  exact h2.congr fun n => (DM_eq S m hp (hu _) (hz _) (hzU _) (hS' n) (hE _)).symm

end IGBlueprint.Lib.N24_3Fin
