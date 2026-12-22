import IGBlueprint.Lib.N27_1Q6Strip
import IGBlueprint.Lib.N24_3FinPath
import IGBlueprint.Lib.N27_1FinLan

/-!
# Node 27.1, piece Q6: the lifted logarithm of the image tip

`early`: the identity `strip_id` holds for all hulls of small capacity in the level. `all_times`: it
holds for the trace of a ray at every time, since the possible full turn is continuous in time.
`tipLog_image`: in the limit at the tip, the lifted logarithm of the tip of the image ray is the image
of the lifted logarithm, with no extra full turn. The tip must not be the seed `0` (`h0`): there the
limit in `tipLog` does not exist.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q6

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N27_1Fin (Lg cor phys_eq E_mem_punc Lg_diff Lg_eq E_mem_D tipLg_lim)
open IGBlueprint.Lib.N22_1Fin (Adm)
open IGBlueprint.Lib.N21_3 (puncDisc HConv)

/-- The lifted logarithm of the image chart is the image of the lifted logarithm. -/
def Good (f : ℂ → ℂ) (a : ℂ → ℝ) (h : ℝ) (G : ℂ → ℂ) (K : Set ℂ) : Prop := ∀ ζ ∈ S h,
  Lg (capOf (f '' K)) (mapOf (f '' K)) (Lam f a h K ζ) = Lg (capOf K) (mapOf K) ζ + G (F K (E ζ))

theorem exp_half_lt : Real.exp (1 / 2) < 2 := by
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  by_contra! h3
  nlinarith

section Chart
variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch U V f g a) {C O : Set ℂ} {h : ℝ}
  (cl : Collar U C O h) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U)
  (hGe : ∀ z ∈ U, z * Complex.exp (G z) = f z)
include c cl hG hGe

theorem early (hG0 : (G 0).im = -a 0) : ∃ s₀ : ℝ, ∀ K, Hull K → K ⊆ C → capOf K ≤ s₀ → Good f a h G K := by
  have hU0 : U ∈ 𝓝 (0 : ℂ) := c.oU.mem_nhds c.zU
  have hf0 : ContinuousAt f 0 := (c.fd.differentiableAt hU0).continuousAt
  have hG0c : ContinuousAt G 0 := (hG.differentiableAt hU0).continuousAt
  have ha0c : ContinuousAt (fun z => a (f z)) 0 := by
    have h1 : ContinuousAt a (f 0) := c.acont.continuousAt (c.oV.mem_nhds (c.fmem c.zU))
    exact h1.comp hf0
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (inter_mem hU0 (inter_mem
    (Metric.continuousAt_iff'.1 hG0c (1 / 2) one_half_pos) (Metric.continuousAt_iff'.1 ha0c 1 one_pos)))
  have hball : ∀ z : ℂ, ‖z‖ < r → z ∈ U ∧ ‖G z - G 0‖ < 1 / 2 ∧ |a (f z) - a 0| < 1 := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hr' (mem_ball_zero_iff.2 hz)
    refine ⟨h1, by rw [← dist_eq_norm]; exact h2, ?_⟩
    have h4 : dist (a (f z)) (a (f 0)) < 1 := h3
    rwa [c.f0, Real.dist_eq] at h4
  set ρ := Real.exp (G 0).re with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hfn : ∀ z : ℂ, ‖z‖ < r → ‖f z‖ ≤ 2 * ρ * ‖z‖ ∧ ρ / 2 * ‖z‖ ≤ ‖f z‖ := fun z hz => by
    obtain ⟨h1, h2, -⟩ := hball z hz
    have h3 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h2)
    rw [Complex.sub_re] at h3
    rw [← hGe z h1, norm_mul, Complex.norm_exp]
    have h4 : Real.exp (G z).re ≤ 2 * ρ := by
      calc _ ≤ Real.exp (1 / 2 + (G 0).re) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp (1 / 2) * ρ := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right exp_half_lt.le hρ0.le
    have h5 : ρ / 2 ≤ Real.exp (G z).re := by
      have h6 : ρ ≤ Real.exp (1 / 2) * Real.exp (G z).re := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have h7 := mul_le_mul_of_nonneg_right exp_half_lt.le (Real.exp_pos (G z).re).le
      linarith
    constructor
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    · rw [mul_comm ‖z‖]; exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
  set y := Real.log 1000 with hy
  have hy0 : 0 < y := Real.log_pos (by norm_num)
  set Y := y + 1 with hY
  have hYp := Real.exp_pos Y
  refine ⟨Real.log (r / (2 * (Real.exp Y + 5))), fun K hK hKC hcap => ?_⟩
  have hc : Real.exp (capOf K) * (Real.exp Y + 5) < r := by
    have h1 := Real.exp_le_exp.2 hcap
    rw [Real.exp_log (by positivity), le_div_iff₀ (by positivity)] at h1
    linarith
  have hsmall : ∀ ζ ∈ S Y, ‖F K (E ζ)‖ < r := fun ζ hζ => by
    have h1 := E_mem hζ
    refine lt_of_le_of_lt ((F_le hK h1.2.le (E_ne ζ)).trans ?_) hc
    have h2 : ‖E ζ‖⁻¹ ≤ Real.exp Y := by
      rw [norm_E, ← Real.exp_neg, neg_neg]; exact Real.exp_le_exp.2 hζ.2.le
    gcongr
  have hKr : ∀ z ∈ K, ‖z‖ < r := fun z hz => by
    refine lt_of_le_of_lt ((norm_le_of_mem hK hz).trans ?_) hc
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hUz : ∀ ζ ∈ S Y, F K (E ζ) ∈ U := fun ζ hζ => (hball _ (hsmall ζ hζ)).1
  refine fun ζ hζ => strip_id c cl hK hKC hG hGe (Y := Y) (by linarith [cl.le]) hUz hy0 (by linarith)
    (fun ζ him => ?_) hζ
  have hζY : ζ ∈ S Y := ⟨by rw [him]; exact hy0, by rw [him]; linarith⟩
  have hn : ‖E ζ‖ = 1 / 1000 := by
    rw [norm_E, him, Real.exp_neg, hy, Real.exp_log (by norm_num), one_div]
  refine ⟨by rw [hn]; norm_num, ?_, ?_⟩
  · refine J_image_small hK (c.hull hK (cl.KU hKC)) hρ0 (fun z hz => (hfn z (hKr z hz)).1) (E_ne ζ) hn
      (hfn _ (hsmall ζ hζY)).2 ?_
    exact (c.ext_iff hK (cl.KU hKC) (hUz ζ hζY)).2 (hK.F_mem (E_mem_punc hζY.1))
  · obtain ⟨-, h1, h2⟩ := hball _ (hsmall ζ hζY)
    have h3 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h1)
    rw [Complex.sub_im, hG0] at h3
    have h4 := abs_lt.1 h2
    have h5 := Real.pi_gt_three
    rw [abs_lt]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

end Chart

/-! ### Continuity of the log chart in the hull -/

theorem cor_eq {K : Set ℂ} (h : Hull K) {ζ : ℂ} (hζ : ζ ∈ H) :
    cor (capOf K) (mapOf K) ζ = -logD (denQ K) (E ζ) := by
  obtain ⟨h1, h2, h3⟩ := logAt_diskB h.spec h.zero
  obtain ⟨h4, h5, h6⟩ := logD_spec h.denQ_props
  refine eqOn_of_exp (S := D) (convex_ball (0 : ℂ) 1).isPreconnected h1.continuousOn h4.continuousOn.neg
    (fun w hw => ?_) zero_mem_D (by simp [h2, h5]) (E_mem_D hζ)
  rw [h3 w hw, Pi.neg_apply, Complex.exp_neg, h6 w hw]
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [h.denQ_props.2.2]; simp [diskB]
  · have hp : w ∈ (puncDisc : Set ℂ) := ⟨hw, hw0⟩
    have hF := h.F_ne hp
    rw [diskB_of_ne hw0, denQ, dslope_of_ne _ hw0, slope_def_field, h.R_zero, h.R_eq hp, sub_zero, sub_zero]
    show (Real.exp (-capOf K) : ℂ) * w * F K w = _
    rw [Real.exp_neg, Complex.ofReal_inv]
    have hc : (Real.exp (capOf K) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    field_simp

theorem Lg_tendsto {K : ℕ → Set ℂ} {K₀ : Set ℂ} (hK : ∀ n, Hull (K n)) (h₀ : Hull K₀) (hc : HConv K K₀)
    {ζ : ℂ} (hζ : ζ ∈ H) {u : ℕ → ℂ} (hu : ∀ n, u n ∈ H) (hlim : Tendsto u atTop (𝓝 ζ)) :
    Tendsto (fun n => Lg (capOf (K n)) (mapOf (K n)) (u n)) atTop (𝓝 (Lg (capOf K₀) (mapOf K₀) ζ)) := by
  have h2 := log_tendsto (denQ_tendsto hK h₀ hc) (fun n => (hK n).denQ_props.1.continuousOn)
    (fun n => (logD_spec (hK n).denQ_props).1.continuousOn) (logD_spec h₀.denQ_props).1.continuousOn
    (fun n => (logD_spec (hK n).denQ_props).2.1) (logD_spec h₀.denQ_props).2.1
    (fun n => (logD_spec (hK n).denQ_props).2.2) (logD_spec h₀.denQ_props).2.2 (E_mem_D hζ)
    ((E_cont.tendsto ζ).comp hlim)
  have h3 := ((Complex.continuous_ofReal.tendsto _).comp (capOf_tendsto hK h₀ hc)).sub (hlim.const_mul Complex.I)
  have h4 := h3.add h2.neg
  rw [Lg_eq h₀.spec h₀.zero hζ, cor_eq h₀ hζ]
  refine h4.congr fun n => ?_
  rw [Lg_eq (hK n).spec (hK n).zero (hu n), cor_eq (hK n) (hu n)]
  rfl

/-! ### All times -/

section Ray
variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
  (X : Setup U V f g a C O h C' O' h') {e : PlaneRay} {T₀ : ℝ} (m : Emb f C C' e T₀) {G : ℂ → ℂ}
  (hG : DifferentiableOn ℂ G U) (hGe : ∀ z ∈ U, z * Complex.exp (G z) = f z)
include X hGe

theorem good_exp {K : Set ℂ} (hK : Hull K) (hKC : K ⊆ C) {ζ : ℂ} (hζ : ζ ∈ S h) :
    Complex.exp (Lg (capOf (f '' K)) (mapOf (f '' K)) (Lam f a h K ζ)) =
      Complex.exp (Lg (capOf K) (mapOf K) ζ + G (F K (E ζ))) := by
  have l := Lam_spec X.c X.cl hK hKC (a := a)
  have hU := X.cl.memU hK hKC (E_mem hζ)
  rw [phys_eq (X.c.hull hK (X.cl.KU hKC)) (l.upper ζ hζ), l.exp ζ hζ, F_LL X.c X.cl hK hKC (E_mem hζ),
    Complex.exp_add, phys_eq hK hζ.1, hGe _ hU]

include hG in
theorem good_of_point {K : Set ℂ} (hK : Hull K) (hKC : K ⊆ C) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ S h)
    (he : Lg (capOf (f '' K)) (mapOf (f '' K)) (Lam f a h K ζ₀) = Lg (capOf K) (mapOf K) ζ₀ + G (F K (E ζ₀))) :
    Good f a h G K := by
  have l := Lam_spec X.c X.cl hK hKC (a := a)
  have hK' := X.c.hull hK (X.cl.KU hKC)
  refine eqOn_of_exp (convex_S h).isPreconnected ?_ ?_ (fun ζ hζ => good_exp X hGe hK hKC hζ) hζ₀ he
  · exact (Lg_diff hK'.spec hK'.zero).continuousOn.comp (l.diff.mono S_sub_T).continuousOn l.upper
  · refine ((Lg_diff hK.spec hK.zero).continuousOn.mono fun ζ hζ => hζ.1).add (hG.continuousOn.comp ?_
      fun ζ hζ => X.cl.memU hK hKC (E_mem hζ))
    exact hK.F_diff.continuousOn.comp E_cont.continuousOn fun ζ hζ => Col_sub (E_mem hζ)

include m hG

theorem all_times (hG0 : (G 0).im = -a 0) {s : ℝ} (hs : s ≤ T₀) : Good f a h G (e.trace s) := by
  obtain ⟨s₀, hs₀⟩ := early X.c X.cl hG hGe hG0
  have hp := X.cl.pos
  set ζ₀ : ℂ := ((h / 4 : ℝ) : ℂ) * Complex.I with hζ₀
  have him : ζ₀.im = h / 4 := by rw [hζ₀, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have hS : ζ₀ ∈ S h := ⟨by rw [him]; linarith, by rw [him]; linarith⟩
  have hHS : ζ₀ ∈ H := hS.1
  refine good_of_point X hG hGe (m.hull hs) (m.sC hs) hS ?_
  have hx : min s₀ s ∈ Iic T₀ := (min_le_right _ _).trans hs
  refine eqOn_of_exp (S := Iic T₀)
    (a := fun s => Lg (capOf (f '' e.trace s)) (mapOf (f '' e.trace s)) (Lam f a h (e.trace s) ζ₀))
    (b := fun s => Lg (capOf (e.trace s)) (mapOf (e.trace s)) ζ₀ + G (F (e.trace s) (E ζ₀)))
    isPreconnected_Iic ?_ ?_ (fun t ht => good_exp X hGe (m.hull ht) (m.sC ht) hS) hx ?_ hs
  · refine continuousOn_of_seq fun t ht u hu hlim => ?_
    have hc := hconv_trace m.geo ht hu hlim
    have hKn := fun n => m.hull (hu n)
    have hKC := fun n => m.sC (hu n)
    refine Lg_tendsto (fun n => X.c.hull (hKn n) (X.cl.KU (hKC n))) (X.c.hull (m.hull ht) (X.cl.KU (m.sC ht)))
      (image_hconv X.c X.cl hKC (m.sC ht) hc) ((Lam_spec X.c X.cl (m.hull ht) (m.sC ht)).upper _ hS)
      (fun n => (Lam_spec X.c X.cl (hKn n) (hKC n)).upper _ hS) ?_
    exact Lam_tendsto X.c X.cl hKn hKC (m.hull ht) (m.sC ht) hc (by rw [him]; linarith) (by rw [him]; linarith)
      tendsto_const_nhds
  · refine continuousOn_of_seq fun t ht u hu hlim => ?_
    have hc := hconv_trace m.geo ht hu hlim
    have hKn := fun n => m.hull (hu n)
    have hU := X.cl.memU (m.hull ht) (m.sC ht) (E_mem hS)
    refine (Lg_tendsto hKn (m.hull ht) hc hHS (fun _ => hHS) tendsto_const_nhds).add ?_
    exact ((hG.differentiableAt (X.c.oU.mem_nhds hU)).continuousAt.tendsto).comp
      (F_tendsto hKn (m.hull ht) hc (Col_sub (E_mem hS)) tendsto_const_nhds)
  · exact hs₀ _ (m.hull hx) (m.sC hx) (by rw [capOf_trace m.geo hx]; exact min_le_left _ _) _ hS

/-- The lifted logarithm of the tip of the image ray. -/
theorem tipLog_img (hG0 : (G 0).im = -a 0) {s : ℝ} (hs : s ≤ T₀) (h0 : e.η s ≠ 0) :
    (imgRay f a h e T₀).tipLog (clk f e s) = e.tipLog s + G (e.η s) := by
  have hK := m.hull hs
  have hKC := m.sC hs
  have hp := X.cl.pos
  have l := Lam_spec X.c X.cl hK hKC (a := a)
  have hUK : e.trace s ⊆ U := X.cl.KU hKC
  have hηK : e.η s ∈ e.trace s := mem_insert_of_mem _ ⟨s, self_mem_Iic, rfl⟩
  set θ : ℝ := -e.U s with hθ
  have hcl : (θ : ℂ) ∈ closure (S h) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨(θ : ℂ) + ((min (ε / 2) (h / 2) : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · constructor
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
        positivity
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
        linarith [min_le_right (ε / 2) (h / 2)]
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith [min_le_left (ε / 2) (h / 2)]
  have : (𝓝[S h] (θ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hSH : 𝓝[S h] (θ : ℂ) ≤ 𝓝[H] (θ : ℂ) := nhdsWithin_mono _ fun z hz => hz.1
  -- the old tip
  have h1 : Tendsto (Lg (capOf (e.trace s)) (mapOf (e.trace s))) (𝓝[S h] (θ : ℂ)) (𝓝 (e.tipLog s)) := by
    rw [capOf_trace m.geo hs, mapOf_trace m.geo hs]
    exact (tipLg_lim (m.geo.2.2.2 s hs).2.1 h0).mono_left hSH
  have h2 : Tendsto (fun ζ => G (F (e.trace s) (E ζ))) (𝓝[S h] (θ : ℂ)) (𝓝 (G (e.η s))) := by
    refine ((hG.differentiableAt (X.c.oU.mem_nhds (hUK hηK))).continuousAt.tendsto).comp ?_
    have hn : ‖E (θ : ℂ)‖ = 1 := by simp [norm_E]
    have h3 := (hK.F_cont (E θ) ⟨by simp [hn], E_ne _⟩).tendsto
    rw [E_ofReal, hθ, F_driver m.geo hs] at h3
    refine h3.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (E_cont.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ
      exact ⟨by simpa using (E_mem hζ).2.le, E_ne ζ⟩
  -- the new tip
  have hr : clk f e s ≤ clk f e T₀ := clk_le X m hs
  have hgeo := geo_img X m
  have h3 : Tendsto (Lg (capOf (f '' e.trace s)) (mapOf (f '' e.trace s)))
      (𝓝[H] ((-(imgRay f a h e T₀).U (clk f e s) : ℝ) : ℂ)) (𝓝 ((imgRay f a h e T₀).tipLog (clk f e s))) := by
    rw [← img_inv X m hs]
    refine tipLg_lim (hgeo.2.2.2 _ hr).2.1 ?_
    show (imgRay f a h e T₀).η (clk f e s) ≠ 0
    rw [img_eta X m hs]
    intro h4
    exact h0 (X.c.bij.injOn (hUK hηK) X.c.zU (h4.trans X.c.f0.symm))
  have h4 : Tendsto (Lam f a h (e.trace s)) (𝓝[S h] (θ : ℂ))
      (𝓝[H] ((-(imgRay f a h e T₀).U (clk f e s) : ℝ) : ℂ)) := by
    rw [img_U X m hs, neg_neg, ← Lam_ofReal X.c X.cl hK hKC]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((l.diff.differentiableAt ((isOpen_T h).mem_nhds (ofReal_mem_T hp θ))).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ using l.upper ζ hζ
  refine tendsto_nhds_unique ((h3.comp h4).congr' ?_) (h1.add h2)
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  exact all_times X m hG hGe hG0 hs ζ hζ

end Ray

/-- **The lifted logarithm of the image tip**, away from the seed. -/
theorem tipLog_image {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
    {B : Window} (X : Ctx U V f g a C O h C' O' h' B) {p : Seed} {e : PlaneRay} (hA : Adm p B e) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (points U)) (hGe : ∀ z ∈ points U, z * Complex.exp (G z) = f z)
    (hG0 : (G 0).im = -a 0) {s : ℝ} (hs : s ≤ e.exitTime B) (h0 : e.η s ≠ 0) :
    (imgE f a h B e).tipLog (clk f e s) = e.tipLog s + G (e.η s) :=
  tipLog_img X.S (emb_of X hA) hG hGe hG0 hs h0

end IGBlueprint.Lib.N27_1Q6
