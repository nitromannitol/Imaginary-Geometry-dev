import IGBlueprint.Lib.N72_0FinTwm

/-!
# Node 72.0: the difference of the means tends to zero at the trace

`Src`: a chart with a common collar, a level about the source and the logarithm of `f z / z`. `DM_eq`, `DM_tendsto` as in `N24_3FinBank`, for any seed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N72_0Fin.Cov

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin hiding chartTerm_eq extMean_eq extMean_harmonic DM DM_harmonic DM_eq DM_tendsto
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

/-- A setup of 24.3 with a level about the source and a logarithm of the chart. -/
structure Src (U V : Set ℂ) (f g : ℂ → ℂ) (a : ℂ → ℝ) (C O : Set ℂ) (h : ℝ) (C' O' : Set ℂ) (h' : ℝ) (ℓ : ℂ → ℂ) : Prop where
  S : Setup U V f g a C O h C' O' h'
  t : Twist U f a ℓ
  z : (0 : ℂ) ∈ interior C

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ} {ℓ : ℂ → ℂ}
  (R : Src U V f g a C O h C' O' h' ℓ) {e : PlaneRay} {T : ℝ} (m : Emb f C C' e T)

include R in
theorem Src.cor_harmonic (p : Seed) : Harmonic V (cor p a ℓ g) := fun z hz => by
  have c := R.S.c
  have h0 : AnalyticAt ℂ (fun w => ℓ (g w)) z :=
    ((R.t.diff.comp c.gd fun z hz => c.gmem hz).analyticAt (c.oV.mem_nhds hz))
  have h2 := ((N21_3.harmonicAt_const_mul (N4_1.harmonicOnNhd_lift c.oV c.gd ⟨c.acont,c.arg⟩ z hz) p.σ).add
    (N21_3.harmonicAt_const_mul h0.harmonicAt_im (-p.A))).add (N21_3.harmonicAt_const_mul h0.harmonicAt_re (-p.b))
  refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun x => ?_)).2 h2
  show p.σ*a x - p.A*_ - p.b*_ = p.σ*a x + -p.A*_ + -p.b*_
  ring

include R m in
/-- **The sheet.** -/
theorem gap_trace {s : ℝ} (hs : s ≤ T) {ζ : ℂ} (hζ : ζ ∈ S h) : gap f a h ℓ (e.trace s) ζ = 0 := by
  have c := R.S.c
  have cl := R.S.cl
  have t := R.t
  have hg := m.geo
  obtain ⟨δ,hδ,hst⟩ := exists_star c t
  obtain ⟨δ',hδ',hb⟩ := Metric.isOpen_iff.1 isOpen_interior 0 R.z
  set ρ := min δ δ'/2
  have hm : 0 < min δ δ' := lt_min hδ hδ'
  have hρ : 0 < ρ := half_pos hm
  have hρ1 : ρ < min δ δ' := half_lt_self hm
  obtain ⟨-,h2,h3⟩ := hst ρ hρ (hρ1.trans_le (min_le_left _ _))
  have hC : closedBall (0 : ℂ) ρ ⊆ C := (closedBall_subset_ball (hρ1.trans_le (min_le_right _ _))).trans (hb.trans interior_subset)
  -- an early trace
  obtain ⟨s₁,hs₁⟩ := eventually_atBot.1 (hg.1.eventually (closedBall_mem_nhds (0 : ℂ) hρ))
  set s₀ := min s₁ s
  have hs₀ : s₀ ≤ T := (min_le_right _ _).trans hs
  have hsm : e.trace s₀ ⊆ closedBall 0 ρ := by
    rintro z (rfl | ⟨u,hu,rfl⟩)
    · simp [hρ.le]
    · exact hs₁ u (le_trans hu (min_le_left _ _))
  have hh : (h/4 : ℝ) * Complex.I ∈ N24_3Fin.S (h/2) := by have := cl.pos; constructor <;> simp <;> linarith
  have hh' : (h/4 : ℝ) * Complex.I ∈ N24_3Fin.S h := ⟨hh.1,hh.2.trans (half_lt_self cl.pos)⟩
  have h4 := gap_small c cl t (m.hull hs₀) hρ hsm hC h2 h3 hh'
  have h5 := const_of_exp (I := Iic T) (G := fun s => gap f a h ℓ (e.trace s) ((h/4 : ℝ) * Complex.I)) isPreconnected_Iic
    (fun s hs u hu ht => gap_tendsto c cl t (fun n => m.hull (hu n)) (fun n => m.sC (hu n)) (m.hull hs) (m.sC hs)
      (hconv_trace hg hs hu ht) hh) (fun s hs => gap_exp c cl t (m.hull hs) (m.sC hs) hh') hs hs₀
  rw [gap_const c cl t (m.hull hs) (m.sC hs) hζ hh',h5,h4]

/-- The weight in terms of the singularity. -/
theorem seed_weight (p : Seed) : (1+p.ρ/2)/Real.sqrt p.q = p.σ + p.A := by
  have e : p.A = (p.ρ+2)*(π/Real.sqrt p.q)/(2*π) - p.σ := rfl
  have := Real.pi_pos.ne'
  rw [e]
  by_cases hq : Real.sqrt p.q = 0
  · rw [hq]; simp
  · field_simp; ring

def DM (f : ℂ → ℂ) (a : ℂ → ℝ) (κ : ℂ → ℝ) (h : ℝ) (e : PlaneRay) (T : ℝ) (p : Seed) (s : ℝ) (z : ℂ) : ℝ :=
  (imgRay f a h e T).extMean p (clk f e s) (f z) - e.extMean p s z + κ (f z)

include R m

theorem DM_harmonic (p : Seed) {s : ℝ} (hs : s ≤ T) :
    Harmonic (ext (e.trace s) ∩ U) (DM f a (cor p a ℓ g) h e T p s) := fun z hz => by
  have hK := m.hull hs
  have h1 := extMean_harmonic (geo_img R.S m) (clk_le R.S m hs) p (f z) (by
    rw [img_trace R.S m hs]; exact (R.S.c.ext_iff hK (R.S.cl.KU (m.sC hs)) hz.2).2 hz.1)
  have hfa := R.S.c.fd.analyticAt (R.S.c.oU.mem_nhds hz.2)
  have h2 := N4_1.harmonicAt_comp h1 hfa
  have h3 := extMean_harmonic m.geo hs p z hz.1
  have h4 := N4_1.harmonicAt_comp (R.cor_harmonic p (f z) (R.S.c.fmem hz.2)) hfa
  exact (h2.sub h3).add h4

/-- The difference of the means is explicit in the lifts. -/
theorem DM_eq (p : Seed) {s : ℝ} (hs : s ≤ T) {z : ℂ} (hz : z ∈ ext (e.trace s)) (hzU : z ∈ U)
    {ζ : ℂ} (hζ : ζ ∈ N24_3Fin.S h) (he : E ζ = J (e.trace s) z) :
    let K := e.trace s
    let L := Lam f a h K
    let r := fun w : ℝ => (1 - E (L ζ - L w)).arg - (1 - E (ζ - w)).arg - ((L ζ - L w).re - (ζ - w).re)/2
    DM f a (cor p a ℓ g) h e T p s z = -(2/Real.sqrt p.q)*r (-e.U s) - p.ρ/Real.sqrt p.q*r (-e.V s) +
      p.σ*(kap f a K (F K (E ζ)) - (L ζ - ζ).re) - p.b*(L ζ - ζ).im := by
  intro K L r
  have hK := m.hull hs
  have hKC := m.sC hs
  have hzF : F K (E ζ) = z := by rw [he]; exact hK.F_J hz
  have hz' : f z ∈ ext (f '' K) := (R.S.c.ext_iff hK (R.S.cl.KU hKC) hzU).2 hz
  have hJ' : J (f '' K) (f z) = E (L ζ) := by
    rw [(Lam_spec R.S.c R.S.cl hK hKC).exp ζ hζ,LL,hzF]
  have hL : ∀ x : ℝ, L x = ell f a h K x := fun x => Lam_ofReal R.S.c R.S.cl hK hKC x
  have hU := img_U R.S m hs
  have hV := img_V (f := f) (a := a) (h := h) (e := e) (T := T) (clk f e s)
  rw [back_clk R.S m hs] at hV
  unfold DM
  rw [extMean_eq m.geo hs p hz,extMean_eq (geo_img R.S m) (clk_le R.S m hs) p (by rw [img_trace R.S m hs]; exact hz'),
    img_trace R.S m hs,hJ',hU,hV]
  have e1 : ∀ x : ℝ, J K z * cis x = E (ζ - (-x : ℝ)) := fun x => by
    rw [← he,cis_eq_E,← E_add]; congr 1; push_cast; ring
  have e2 : ∀ x : ℝ, E (L ζ) * cis (-ell f a h K x) = E (L ζ - L x) := fun x => by
    rw [cis_eq_E,← E_add,hL]; congr 1; push_cast; ring
  rw [e1,e1,e2,e2]
  have h3 : kap f a K (F K (E ζ)) = turn (f '' K) (f z) - turn K z + a (f z) := by rw [hzF]; rfl
  rw [h3]
  have h5 := gap_trace R m hs hζ
  have hzF' : F (e.trace s) (E ζ) = z := hzF
  have h5r := congrArg Complex.re h5
  have h5i := congrArg Complex.im h5
  simp only [gap,hzF',Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.zero_re,Complex.zero_im] at h5r h5i
  have hx' : xt p (clk f e s) (f '' K) (f z) = -p.A*(logD (denQ (f '' K)) (LL f K (E ζ))).im - p.b*(logD (denQ (f '' K)) (LL f K (E ζ))).re +
      p.b*capOf (f '' K) := by rw [xt,LL,hzF]; rfl
  have hx : xt p s K z = -p.A*(logD (denQ K) (E ζ)).im - p.b*(logD (denQ K) (E ζ)).re + p.b*capOf K := by
    rw [xt,he,capOf_trace m.geo hs]
  have hk : cor p a ℓ g (f z) = p.σ*a (f z) - p.A*(ℓ z).im - p.b*(ℓ z).re := by rw [cor,R.S.c.gf hzU]
  have hs1 := seed_weight p
  rw [hx',hx,hk]
  simp only [r,hL,Complex.sub_re,Complex.sub_im,Complex.ofReal_re]
  set P := 1/Real.sqrt p.q with hP
  have q2 : (2:ℝ)/Real.sqrt p.q = 2*P := by rw [hP]; ring
  have q3 : p.ρ/Real.sqrt p.q = p.ρ*P := by rw [hP]; ring
  have q4 : ∀ x : ℝ, x/Real.sqrt p.q = x*P := fun x => by rw [hP]; ring
  rw [q4] at hs1
  rw [q2,q3,q4,q4]
  change _ = _
  linear_combination (ζ.re - (Lam f a h (e.trace s) ζ).re)*hs1 + p.b*h5r + p.A*h5i

/-- **The difference of the means vanishes at the trace.** -/
theorem DM_tendsto (p : Seed) {s₀ : ℝ} (hs₀ : s₀ ≤ T) {u : ℕ → ℝ} (hu : ∀ n, u n ≤ T)
    (hlim : Tendsto u atTop (𝓝 s₀)) {z : ℕ → ℂ} (hz : ∀ n, z n ∈ ext (e.trace (u n))) (hzU : ∀ n, z n ∈ U)
    (h1 : Tendsto (fun n => ‖J (e.trace (u n)) (z n)‖) atTop (𝓝 1)) :
    Tendsto (fun n => DM f a (cor p a ℓ g) h e T p (u n) (z n)) atTop (𝓝 0) := by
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
    filter_upwards [him0.eventually (gt_mem_nhds (half_pos R.S.cl.pos))] with n hn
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
  show Tendsto (fun n => DM f a (cor p a ℓ g) h e T p (u (φ n)) (z (φ n))) atTop (𝓝 0)
  have hS : ∀ n, ζ (φ n) ∈ N24_3Fin.S (h/2) := fun n => hN' _ (Nat.le_add_left _ _)
  have hS' : ∀ n, ζ (φ n) ∈ N24_3Fin.S h := fun n => ⟨(hS n).1,(hS n).2.trans (half_lt_self R.S.cl.pos)⟩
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
  have l₀ := Lam_spec R.S.c R.S.cl (m.hull hs₀) (m.sC hs₀) (a := a)
  have ln := fun n => Lam_spec R.S.c R.S.cl (hKn n) (hKC n) (a := a)
  have hh := half_pos R.S.cl.pos
  -- the lifts on a smaller strip
  have hsm : N24_3Fin.T (h/2) ⊆ N24_3Fin.T h := fun ζ hζ => T_half R.S.cl.pos hζ
  have hkap := kap_lift_tendsto R.S.c R.S.cl hKn hKC (m.hull hs₀) (m.sC hs₀) hHC hζt hS' (a := a)
  have key := fun (y : ℝ) (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝 y)) =>
    arg_tendsto (G := fun n => Lam f a h (e.trace (u (φ n)))) (G₀ := Lam f a h (e.trace s₀)) (ℓ := ell f a h (e.trace s₀))
      (fun n => (ln n).diff.mono hsm) (l₀.diff.mono hsm) (Lam_tlu R.S.c R.S.cl hKn hKC (m.hull hs₀) (m.sC hs₀) hHC) hh
      (fun n ζ hζ => (ln n).per ζ (hsm hζ)) (Lam_ofReal R.S.c R.S.cl (m.hull hs₀) (m.sC hs₀))
      (ell_strictMono R.S.c R.S.cl (m.hull hs₀) (m.sC hs₀)) (ell_add R.S.c R.S.cl (m.hull hs₀) (m.sC hs₀)) l₀.dpos
      (fun n => (ln n).real) (fun n ζ hζ => (ln n).upper ζ ⟨hζ.1,hζ.2.trans (half_lt_self R.S.cl.pos)⟩) (y := y) hζt hS hw
  have hLt := (Lam_tendsto R.S.c R.S.cl hKn hKC (m.hull hs₀) (m.sC hs₀) hHC (ζ := (x:ℂ)) (by simp) (by simpa using hh) hζt (a := a)).sub hζt
  have hLi := (Complex.continuous_im.tendsto _).comp hLt
  rw [Complex.sub_im,l₀.real,Complex.ofReal_im,sub_zero] at hLi
  have h2 := ((((key _ _ hUt.neg).const_mul (-(2/Real.sqrt p.q))).sub ((key _ _ hVt).const_mul (p.ρ/Real.sqrt p.q))).add
    (hkap.const_mul p.σ)).sub (hLi.const_mul p.b)
  simp only [mul_zero,sub_zero,add_zero] at h2
  exact h2.congr fun n => (DM_eq R m p (hu _) (hz _) (hzU _) (hS' n) (hE _)).symm

end IGBlueprint.Lib.N72_0Fin.Cov
