import IGBlueprint.Lib.N24_3FinLip

/-! # Node 24.3: continuity in the hull of the lifted image map

`Lam f a h K` converges along Hausdorff convergent hulls, up to the real line (`Lam_tendsto`).
On the real line it is an increasing circle lift `ell`, whose inverse is the lift of the inverse
chart (`Lam_symm`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

theorem hconv_image {f : ℂ → ℂ} {C : Set ℂ} (hC : IsCompact C) (hf : ContinuousOn f C) {K : ℕ → Set ℂ} {K₀ : Set ℂ}
    (hK : ∀ n, K n ⊆ C) (h₀ : K₀ ⊆ C) (hc : HConv K K₀) : HConv (fun n => f '' K n) (f '' K₀) := by
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff.1 (hC.uniformContinuousOn_of_continuous hf) ε hε
  filter_upwards [hc δ hδ] with n hn
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,hzy⟩ := hn.1 z hz
    exact ⟨f y,⟨y,hy,rfl⟩,hδ' z (hK n hz) y (h₀ hy) hzy⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,hzy⟩ := hn.2 y hy
    exact ⟨f z,⟨z,hz,rfl⟩,hδ' z (hK n hz) y (h₀ hy) hzy⟩

theorem hconv_sub {K : ℕ → Set ℂ} {K₀ : Set ℂ} (hc : HConv K K₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    HConv (fun n => K (φ n)) K₀ := fun ε hε => hφ.eventually (hc ε hε)

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch U V f g a) {C O : Set ℂ} {h : ℝ} (cl : Collar U C O h)
include c cl

section Seq
variable {K : ℕ → Set ℂ} {K₀ : Set ℂ} (hK : ∀ n, Hull (K n)) (hKC : ∀ n, K n ⊆ C) (h₀ : Hull K₀) (h₀C : K₀ ⊆ C)
  (hc : HConv K K₀)
include hK hKC h₀ h₀C hc

omit hK h₀ in
theorem image_hconv : HConv (fun n => f '' K n) (f '' K₀) :=
  hconv_image cl.level.hull.comp (c.fd.continuousOn.mono cl.level.sub) hKC h₀C hc

theorem cap_image_tendsto : Tendsto (fun n => capOf (f '' K n)) atTop (𝓝 (capOf (f '' K₀))) :=
  capOf_tendsto (fun n => c.hull (hK n) (cl.KU (hKC n))) (c.hull h₀ (cl.KU h₀C)) (image_hconv c cl hKC h₀C hc)

omit hKC in
theorem fF_tendsto {w : ℂ} (hw : w ∈ Col h) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun n => f (F (K n) (u n))) atTop (𝓝 (f (F K₀ w))) := by
  have h1 := F_tendsto hK h₀ hc (Col_sub hw) hu
  have hU := cl.memU h₀ h₀C hw
  exact ((c.fd.continuousOn _ hU).continuousAt (c.oU.mem_nhds hU)).tendsto.comp h1

theorem LL_tendsto {w : ℂ} (hw : w ∈ Col h) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 w)) :
    Tendsto (fun n => LL f (K n) (u n)) atTop (𝓝 (LL f K₀ w)) :=
  (J_tendsto (fun n => c.hull (hK n) (cl.KU (hKC n))) (c.hull h₀ (cl.KU h₀C)) (image_hconv c cl hKC h₀C hc)
    (image_mem c cl h₀ h₀C hw) (fF_tendsto c cl hK h₀ h₀C hc hw hu)).2

theorem LL_tlu : TendstoLocallyUniformlyOn (fun n => LL f (K n)) (LL f K₀) atTop (Col h) :=
  tlu_of_seq (LL_diff c cl h₀ h₀C).continuousOn fun φ hφ _ hw _ _ hu =>
    LL_tendsto c cl (fun n => hK (φ n)) (fun n => hKC (φ n)) h₀ h₀C (hconv_sub hc hφ.tendsto_atTop) hw hu

theorem kap_tendsto {w : ℂ} (hw : w ∈ Col h) :
    Tendsto (fun n => kap f a (K n) (F (K n) w)) atTop (𝓝 (kap f a K₀ (F K₀ w))) := by
  have hU := cl.memU h₀ h₀C hw
  have h1 := F_tendsto hK h₀ hc (Col_sub hw) (tendsto_const_nhds (x := w))
  have h2 := fF_tendsto c cl hK h₀ h₀C hc hw tendsto_const_nhds
  have h3 := turn_tendsto (fun n => c.hull (hK n) (cl.KU (hKC n))) (c.hull h₀ (cl.KU h₀C))
    (image_hconv c cl hKC h₀C hc) (image_mem c cl h₀ h₀C hw) h2
  have h4 := turn_tendsto hK h₀ hc (h₀.F_mem (Col_sub hw)) h1
  have h5 := ((c.acont _ (c.fmem hU)).continuousAt (c.oV.mem_nhds (c.fmem hU))).tendsto.comp h2
  exact (h3.sub h4).add h5

end Seq

/-- Uniform bound for the imaginary part of the lifts, in terms of the image capacity. -/
theorem exists_im_bound : ∃ R > 0, ∀ K, Hull K → K ⊆ C → ∀ ζ ∈ S h,
    (Lam f a h K ζ).im ≤ Real.log (R*Real.exp (-capOf (f '' K)) + 5) := by
  obtain ⟨B,hB,hOB,hBU⟩ := cl.relc
  obtain ⟨R,hR⟩ := (hB.image_of_continuousOn (c.fd.continuousOn.mono hBU)).isBounded.exists_norm_le
  refine ⟨max R 1,by positivity,fun K hK hKC ζ hζ => ?_⟩
  have hw := E_mem hζ
  have hK' := c.hull hK (cl.KU hKC)
  have hp := mem_punc.1 (LL_mem c cl hK hKC hw)
  have hn0 : 0 < ‖LL f K (E ζ)‖ := norm_pos_iff.2 hp.2
  have h1 : (Lam f a h K ζ).im = Real.log ‖LL f K (E ζ)‖⁻¹ := by
    rw [← (Lam_spec c cl hK hKC).exp ζ hζ,norm_E,← Real.exp_neg,Real.log_exp,neg_neg]
  rw [h1]
  refine Real.log_le_log (inv_pos.2 hn0) ?_
  have h2 := hK'.F_est hp.1.le hp.2
  rw [F_LL c cl hK hKC hw] at h2
  have h3 : ‖f (F K (E ζ))‖ ≤ max R 1 := (hR _ ⟨_,hOB (cl.mem K hK hKC _ hw.1 hw.2.le),rfl⟩).trans (le_max_left _ _)
  set e := Real.exp (capOf (f '' K))
  have he : 0 < e := Real.exp_pos _
  have h4 : ‖(e : ℂ)/LL f K (E ζ)‖ = e*‖LL f K (E ζ)‖⁻¹ := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg he.le,div_eq_mul_inv]
  have h5 := norm_sub_norm_le ((e : ℂ)/LL f K (E ζ)) (f (F K (E ζ)))
  rw [norm_sub_rev] at h2
  rw [h4] at h5
  have h6 : e*‖LL f K (E ζ)‖⁻¹ ≤ max R 1 + 5*e := by linarith
  rw [Real.exp_neg]
  refine le_of_mul_le_mul_left ?_ he
  calc _ ≤ _ := h6
    _ = e*(max R 1*e⁻¹+5) := by field_simp

/-- **Continuity of the lift in the hull.** -/
theorem Lam_tendsto {K : ℕ → Set ℂ} {K₀ : Set ℂ} (hK : ∀ n, Hull (K n)) (hKC : ∀ n, K n ⊆ C) (h₀ : Hull K₀)
    (h₀C : K₀ ⊆ C) (hc : HConv K K₀) {ζ : ℂ} (hζ0 : 0 ≤ ζ.im) (hζ : ζ.im < h/2) {z : ℕ → ℂ}
    (hz : Tendsto z atTop (𝓝 ζ)) :
    Tendsto (fun n => Lam f a h (K n) (z n)) atTop (𝓝 (Lam f a h K₀ ζ)) := by
  obtain ⟨R,hR,hb⟩ := exists_im_bound c cl
  have hcap := cap_image_tendsto c cl hK hKC h₀ h₀C hc
  obtain ⟨N,hN⟩ := (hcap.eventually (Ioi_mem_nhds (sub_one_lt (capOf (f '' K₀))))).exists_forall_of_atTop
  set M := Real.log (R*Real.exp (-(capOf (f '' K₀)-1)) + 5)
  have hM : 0 < M := Real.log_pos (by have : 0 < R*Real.exp (-(capOf (f '' K₀)-1)) := by positivity
                                      linarith)
  have hsh : Tendsto (fun n => n+N) atTop atTop := tendsto_add_atTop_nat N
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  refine lift_tendsto (fun n => collarMap c cl (hK (n+N)) (hKC (n+N))) (fun n => Lam_spec c cl (hK (n+N)) (hKC (n+N)))
    (collarMap c cl h₀ h₀C) (Lam_spec c cl h₀ h₀C) hM (fun n ζ hζ => (hb _ (hK (n+N)) (hKC (n+N)) ζ hζ).trans ?_)
    (LL_tlu c cl (fun n => hK (n+N)) (fun n => hKC (n+N)) h₀ h₀C (hconv_sub hc hsh))
    (fun w hw => (kap_tendsto c cl hK hKC h₀ h₀C hc hw).comp hsh) hζ0 hζ (hz.comp hsh)
  have h1 : capOf (f '' K₀) - 1 < capOf (f '' K (n+N)) := hN (n+N) (Nat.le_add_left _ _)
  refine Real.log_le_log (by positivity) ?_
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h1.le)) hR.le
  linarith

section One
variable {K : Set ℂ} (hK : Hull K) (hKC : K ⊆ C)
include hK hKC

/-- The lifts intertwine the exterior charts, including boundary values. -/
theorem F_Lam {ζ : ℂ} (hζ0 : 0 ≤ ζ.im) (hζ : ζ.im < h) : F (f '' K) (E (Lam f a h K ζ)) = f (F K (E ζ)) := by
  have l := Lam_spec c cl hK hKC (a := a)
  have hK' := c.hull hK (cl.KU hKC)
  have hin : ∀ ζ ∈ S h, F (f '' K) (E (Lam f a h K ζ)) = f (F K (E ζ)) := fun ζ hζ => by
    rw [l.exp ζ hζ,F_LL c cl hK hKC (E_mem hζ)]
  rcases hζ0.eq_or_lt with h0 | h0
  · have hre : ((ζ.re : ℝ) : ℂ) = ζ := Complex.ext (by simp) (by simp [← h0])
    have hT : ζ ∈ T h := by show |ζ.im| < h; rw [← h0,abs_zero]; exact cl.pos
    have hn1 : ‖E ζ‖ = 1 := by rw [norm_E,← h0]; simp
    have hG : (Lam f a h K ζ).im = 0 := by have := l.real ζ.re; rwa [hre] at this
    have hn2 : ‖E (Lam f a h K ζ)‖ = 1 := by rw [norm_E,hG]; simp
    have hne : (𝓝[S h] ζ).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
      refine ⟨ζ + (min (ε/2) (h/2) : ℝ)*Complex.I,?_,?_⟩
      · have h1 : 0 < min (ε/2) (h/2) := lt_min (half_pos hε) (half_pos cl.pos)
        have h2 : min (ε/2) (h/2) < h := (min_le_right _ _).trans_lt (half_lt_self cl.pos)
        constructor <;> simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,
          Complex.ofReal_im,Complex.I_re,mul_zero,add_zero,← h0,zero_add] <;> assumption
      · have h1 : 0 < min (ε/2) (h/2) := lt_min (half_pos hε) (half_pos cl.pos)
        rw [dist_eq_norm,sub_add_cancel_left,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
          Real.norm_of_nonneg h1.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hmem : ∀ {u : ℂ}, u ∈ S h → E u ∈ closedBall (0 : ℂ) 1 \ {0} := fun hu =>
      ⟨by simpa using (E_mem hu).2.le,E_ne _⟩
    have hU := cl.KU hKC (hK.F_circle hn1)
    have hlim1 : Tendsto (fun u => f (F K (E u))) (𝓝[S h] ζ) (𝓝 (f (F K (E ζ)))) := by
      refine ((c.fd.continuousOn _ hU).continuousAt (c.oU.mem_nhds hU)).tendsto.comp ?_
      refine (hK.F_cont (E ζ) ⟨by simp [hn1],E_ne _⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨E_cont.continuousAt.mono_left nhdsWithin_le_nhds,?_⟩)
      filter_upwards [self_mem_nhdsWithin] with u hu using hmem hu
    have hlim2 : Tendsto (fun u => F (f '' K) (E (Lam f a h K u))) (𝓝[S h] ζ)
        (𝓝 (F (f '' K) (E (Lam f a h K ζ)))) := by
      refine (hK'.F_cont (E (Lam f a h K ζ)) ⟨by simp [hn2],E_ne _⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(E_cont.continuousAt.comp ((l.diff.differentiableAt ((isOpen_T h).mem_nhds hT)).continuousAt)).mono_left
          nhdsWithin_le_nhds,?_⟩)
      filter_upwards [self_mem_nhdsWithin] with u hu
      refine ⟨?_,E_ne _⟩
      rw [mem_closedBall_zero_iff,norm_E]
      exact Real.exp_le_one_iff.2 (by linarith [l.upper u hu])
    refine tendsto_nhds_unique (hlim2.congr' ?_) hlim1
    filter_upwards [self_mem_nhdsWithin] with u hu using hin u hu
  · exact hin ζ ⟨h0,hζ⟩

omit c cl hK hKC in
/-- The lift on the real line. -/
def ell (f : ℂ → ℂ) (a : ℂ → ℝ) (h : ℝ) (K : Set ℂ) (x : ℝ) : ℝ := (Lam f a h K x).re

theorem Lam_ofReal (x : ℝ) : Lam f a h K x = ell f a h K x :=
  Complex.ext rfl (by rw [(Lam_spec c cl hK hKC).real]; simp)

theorem ell_add (x : ℝ) : ell f a h K (x+2*π) = ell f a h K x + 2*π := by
  have := (Lam_spec c cl hK hKC (a := a)).per x (ofReal_mem_T cl.pos x)
  have h1 := congrArg Complex.re this
  simpa [ell] using h1

theorem ell_hasDerivAt (x : ℝ) : HasDerivAt (ell f a h K) (deriv (Lam f a h K) x).re x := by
  have h1 := ((Lam_spec c cl hK hKC (a := a)).diff.differentiableAt
    ((isOpen_T h).mem_nhds (ofReal_mem_T cl.pos x))).hasDerivAt
  exact h1.real_of_complex

theorem ell_cont : Continuous (ell f a h K) :=
  continuous_iff_continuousAt.2 fun x => (ell_hasDerivAt c cl hK hKC x).continuousAt

theorem ell_strictMono : StrictMono (ell f a h K) :=
  strictMono_of_deriv_pos fun x => by
    rw [(ell_hasDerivAt c cl hK hKC x).deriv]; exact ((Lam_spec c cl hK hKC).dpos x).1

omit hK in
theorem kap_symm {z : ℂ} (hz : z ∈ U) : kap g (fun z => -a (f z)) (f '' K) (f z) = -kap f a K z := by
  simp only [kap,c.image_image (cl.KU hKC),c.gf hz]; ring

theorem LL_symm {w : ℂ} (hw : w ∈ Col h) : LL g (f '' K) (LL f K w) = w := by
  rw [LL,c.image_image (cl.KU hKC),F_LL c cl hK hKC hw,c.gf (cl.memU hK hKC hw),hK.J_F (Col_sub hw)]

/-- **The lift of the inverse chart is the inverse lift.** -/
theorem ell_symm {C' O' : Set ℂ} {h' : ℝ} (cl' : Collar V C' O' h') (hKC' : f '' K ⊆ C') (x : ℝ) :
    ell g (fun z => -a (f z)) h' (f '' K) (ell f a h K x) = x := by
  have hK' := c.hull hK (cl.KU hKC)
  have l := Lam_spec c cl hK hKC (a := a)
  have l' := Lam_spec c.symm cl' hK' hKC'
  set b : ℂ → ℝ := fun z => -a (f z)
  obtain ⟨A,hAd,-,hAr,hAκ⟩ := l.branch
  obtain ⟨A',hAd',-,hAr',hAκ'⟩ := l'.branch
  set y := ell f a h K x
  have hxy : Lam f a h K x = y := Lam_ofReal c cl hK hKC x
  have hxT := ofReal_mem_T cl.pos x
  have hyT := ofReal_mem_T cl'.pos y
  -- approach the real point vertically
  let u : ℕ → ℂ := fun n => x + ((h/((n : ℝ)+2) : ℝ) : ℂ)*Complex.I
  have hu : Tendsto u atTop (𝓝 x) := by
    have h1 : Tendsto (fun n : ℕ => h/((n : ℝ)+2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 := (((Complex.continuous_ofReal.tendsto _).comp h1).mul_const Complex.I).const_add (x : ℂ)
    simpa [u] using h2
  have huS : ∀ n, u n ∈ S h := fun n => by
    have h1 : (u n).im = h/((n : ℝ)+2) := by
      simp only [u,Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,
        Complex.I_re,mul_zero,add_zero]
    refine ⟨h1 ▸ div_pos cl.pos (by positivity),?_⟩
    rw [h1]
    exact div_lt_self cl.pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hv : Tendsto (fun n => Lam f a h K (u n)) atTop (𝓝 (y : ℂ)) := by
    rw [← hxy]
    exact (l.diff.differentiableAt ((isOpen_T h).mem_nhds hxT)).continuousAt.tendsto.comp hu
  have hvS : ∀ᶠ n in atTop, Lam f a h K (u n) ∈ S h' := by
    filter_upwards [hv.eventually ((isOpen_T h').mem_nhds hyT)] with n hn
    have h1 := l.upper _ (huS n)
    have h2 : |(Lam f a h K (u n)).im| < h' := hn
    exact ⟨h1,by rwa [abs_of_pos h1] at h2⟩
  have hw : Tendsto (fun n => Lam g b h' (f '' K) (Lam f a h K (u n))) atTop (𝓝 (Lam g b h' (f '' K) y)) :=
    (l'.diff.differentiableAt ((isOpen_T h').mem_nhds hyT)).continuousAt.tendsto.comp hv
  have hE : ∀ᶠ n in atTop, E (Lam g b h' (f '' K) (Lam f a h K (u n))) = E (u n) := by
    filter_upwards [hvS] with n hn
    rw [l'.exp _ hn,l.exp _ (huS n),LL_symm c cl hK hKC (E_mem (huS n))]
  have hE' : E (Lam g b h' (f '' K) y) = E x :=
    tendsto_nhds_unique (((E_cont.tendsto _).comp hw).congr' hE) ((E_cont.tendsto _).comp hu)
  -- the integer
  have hzero : ∀ᶠ n in atTop, (Lam g b h' (f '' K) (Lam f a h K (u n)) - u n).re =
      (A (u n)).im + (A' (Lam f a h K (u n))).im := by
    filter_upwards [hvS] with n hn
    have h1 := hAκ _ (huS n)
    have h2 := hAκ' _ hn
    rw [l.exp _ (huS n),F_LL c cl hK hKC (E_mem (huS n)),kap_symm c cl hKC (cl.memU hK hKC (E_mem (huS n))),h1] at h2
    simp only [Complex.sub_re] at h2 ⊢
    linarith
  have hlim1 : Tendsto (fun n => (A (u n)).im + (A' (Lam f a h K (u n))).im) atTop (𝓝 0) := by
    have h1 := (Complex.continuous_im.tendsto _).comp
      ((hAd.differentiableAt ((isOpen_T h).mem_nhds hxT)).continuousAt.tendsto.comp hu)
    have h2 := (Complex.continuous_im.tendsto _).comp
      ((hAd'.differentiableAt ((isOpen_T h').mem_nhds hyT)).continuousAt.tendsto.comp hv)
    have h3 := h1.add h2
    rw [hAr x,hAr' y,add_zero] at h3
    exact h3
  have hlim2 := (Complex.continuous_re.tendsto _).comp (hw.sub hu)
  have h1 : (Lam g b h' (f '' K) y - x).re = 0 :=
    tendsto_nhds_unique hlim2 (hlim1.congr' (hzero.mono fun n hn => hn.symm))
  rw [Complex.sub_re,Complex.ofReal_re] at h1
  exact sub_eq_zero.1 h1

end One

end IGBlueprint.Lib.N24_3Fin
