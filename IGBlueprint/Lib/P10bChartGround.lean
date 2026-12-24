import IGBlueprint.Lib.P10bChartBank
import IGBlueprint.Lib.PrintedP10bPush

/-! # Grounded fields through a chart, for a general seed

The image field is the pull back of the field plus the chart correction, and a grounded field
stays grounded: the difference of the means has no charge off the trace and vanishes at it. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real ComplexConjugate Classical

namespace IGBlueprint.PrintedIV.P10bChart
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)
open IGBlueprint.Lib.N22_1Fin (ne_zero_of_outside loss_le exterior_anti)

local notation "sm" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The image mean. -/
def meanN (g : ℂ → ℂ) (χ m₀ : ℂ → ℝ) (z : ℂ) : ℝ := m₀ (g z) + χ z

theorem meanN_harm {U V : Set ℂ} {f g : ℂ → ℂ} {a χ m₀ : ℂ → ℝ} (c : Ch U V f g a) (hm : Harmonic U m₀)
    (hχ : Harmonic V χ) : Harmonic V (meanN g χ m₀) := fun z hz =>
  (N4_1.harmonicAt_comp (hm _ (c.gmem hz)) (c.gd.analyticAt (c.oV.mem_nhds hz))).add (hχ z hz)

/-- The difference of the means on the exterior, and zero on the closed-off part. -/
def DDc (f g : ℂ → ℂ) (a ℓ : ℂ → ℝ) (h : ℝ) (e : PlaneRay) (T : ℝ) (p : Seed)
    (s : ℝ) (z : ℂ) : ℝ := if z ∈ e.exterior s then DC f g a ℓ h e T p s z else 0

variable {U V : Window} {f g : ℂ → ℂ} {a ℓ : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
  (S : Setup (points U) (points V) f g a C O h C' O' h')

include S in
theorem chart_harm (hℓc : ContinuousOn ℓ (points V)) (hℓa : ∀ w ∈ points V, ArgOf (ℓ w) (dslope g 0 w))
    (p : Seed) : Harmonic (points V) (chartAdd g a ℓ p) := fun z hz => by
  have h0V : (0:ℂ) ∈ points V := S.c.f0 ▸ S.c.fmem S.c.zU
  have hd : DifferentiableOn ℂ (dslope g 0) (points V) :=
    (Complex.differentiableOn_dslope (S.c.oV.mem_nhds h0V)).2 S.c.gd
  have h1 := harm_a S z hz
  have h2 := ell_harmonic S.c.oV hd hℓc hℓa hz
  have h3 : InnerProductSpace.HarmonicAt (fun w => Real.log ‖dslope g 0 w‖) z :=
    (hd.analyticAt (S.c.oV.mem_nhds hz)).harmonicAt_log_norm (hℓa _ hz).1
  refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun w => ?_)).2
    (((N21_3.harmonicAt_const_mul h1 (-chi p.q)).add (N21_3.harmonicAt_const_mul h2 (-p.A))).add
      (N21_3.harmonicAt_const_mul h3 (-p.b)))
  show chartAdd g a ℓ p w = -chi p.q*a w + -p.A*ℓ w + -p.b*Real.log ‖dslope g 0 w‖
  unfold chartAdd
  ring

variable {e : PlaneRay} {T : ℝ} (m : Emb f C C' e T)

include S m in
/-- The exterior mean of the image ray. -/
theorem img_ext (p : Seed) {s : ℝ} (_hs : s ≤ T) {z : ℂ} :
    (imgRay f a h e T).extMean p (clk f e s) (f z) =
      e.extMean p s z + chartAdd g a ℓ p (f z) + DC f g a ℓ h e T p s z := by
  have hσ : p.σ = chi p.q := rfl
  unfold DC DM chartAdd
  rw [← hσ]
  ring

variable (hℓc : ContinuousOn ℓ (points V)) (hℓ0 : ℓ 0 = a 0) (hℓa : ∀ w ∈ points V, ArgOf (ℓ w) (dslope g 0 w))
include S m hℓc hℓ0 hℓa

/-- The limit from the open side at the loss time. -/
theorem bank_c (p : Seed) (hq0 : 0 < p.q) {s : ℝ} (hs : s ≤ T) {z : ℂ} (hzU : z ∈ U) (hz : z ∈ e.outside s)
    (hx : z ∉ e.exterior s) {L : ℝ} (hL : Tendsto (fun t => e.extMean p t z) (𝓝[<] (e.loss z)) (𝓝 L)) :
    Tendsto (fun r => (imgRay f a h e T).extMean p r (f z)) (𝓝[<] ((imgRay f a h e T).loss (f z)))
      (𝓝 (L + chartAdd g a ℓ p (f z))) := by
  have hls := (loss_le m.geo.1 (ne_zero_of_outside hz) hx).trans hs
  rw [loss_img S m hs hzU hz hx]
  refine tendsto_of_seq_tendsto fun r hr => ?_
  rw [tendsto_nhdsWithin_iff] at hr
  obtain ⟨hr1,hr2⟩ := hr
  obtain ⟨N,hN⟩ := hr2.exists_forall_of_atTop
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  have hrlt : ∀ n, r (n+N) < clk f e (e.loss z) := fun n => hN _ (Nat.le_add_left _ _)
  set t : ℕ → ℝ := fun n => back f e T (r (n+N))
  have htT : ∀ n, t n ≤ T := fun n => back_le S m _
  have hct : ∀ n, clk f e (t n) = r (n+N) := fun n => by
    rw [clk_back S m,min_eq_left ((hrlt n).le.trans (clk_le S m hls))]
  have htl : ∀ n, t n < e.loss z := fun n => (clk_strict S m).lt_iff_lt (htT n) hls |>.1 (by rw [hct]; exact hrlt n)
  have htt : Tendsto t atTop (𝓝 (e.loss z)) := by
    have h1 := ((back_cont S m).tendsto (clk f e (e.loss z))).comp (hr1.comp (tendsto_add_atTop_nat N))
    rwa [back_clk S m hls] at h1
  have h2 := hL.comp (tendsto_nhdsWithin_iff.2 ⟨htt,Eventually.of_forall htl⟩)
  have h3 := DC_tendsto S m hℓc hℓ0 hℓa p hq0 hls htT htt (z := fun _ => z) (fun n => by
    rw [← (ray_trace m.geo (htT n)).2.1]; exact mem_ext_of_lt m.geo hs hz hx (htl n)) (fun _ => hzU)
    (J_loss m.geo hs hz hx htl htt)
  have h4 := (h3.add h2).add_const (chartAdd g a ℓ p (f z))
  rw [zero_add] at h4
  refine h4.congr fun n => ?_
  simp only [Function.comp]
  rw [← hct,img_ext S m p (htT n)]; ring

theorem mean_c (p : Seed) (hq0 : 0 < p.q) {s : ℝ} (hs : s ≤ T) (hb : e.hasBanks p s) {z : ℂ}
    (hzU : z ∈ points U) (hz : z ∈ e.outside s) :
    (imgRay f a h e T).mean p (clk f e s) (f z) = e.mean p s z + chartAdd g a ℓ p (f z) + DDc f g a ℓ h e T p s z := by
  unfold PlaneRay.mean DDc
  by_cases hx : z ∈ e.exterior s
  · rw [ite_eq_left hx,ite_eq_left hx,ite_eq_left ((mem_img S m hs hzU).2 hx),img_ext S m p hs]
  · rw [ite_eq_right hx,ite_eq_right hx,ite_eq_right (mt (mem_img S m hs hzU).1 hx)]
    have h1 := hb.2 z ⟨hz,hx⟩
    rw [(bank_c S m hℓc hℓ0 hℓa p hq0 hs hzU hz hx h1).limUnder_eq,PlaneRay.mean,ite_eq_right hx,add_zero]

theorem DDc_harm (p : Seed) {s : ℝ} (hs : s ≤ T) :
    Harmonic (points U \ e.trace s) (DDc f g a ℓ h e T p s) := fun z hz => by
  have he := (ray_trace m.geo hs).2.1
  by_cases hx : z ∈ ext (e.trace s)
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (DC_harmonic S m hℓc hℓa p hs z ⟨hx,hz.1⟩)
    filter_upwards [(m.hull hs).isOpen_ext.mem_nhds hx] with w hw
    exact ite_eq_left (he ▸ hw)
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (N21_3.harmonicAt_const 0 z)
    filter_upwards [(m.hull hs).isOpen_pocket.mem_nhds ⟨hz.2,hx⟩] with w hw
    exact ite_eq_right (he ▸ hw.2)

theorem DDc_small (p : Seed) (hq0 : 0 < p.q) {s : ℝ} (hs : s ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ points U \ e.trace s, (∃ y ∈ e.trace s, dist z y < δ) → |DDc f g a ℓ h e T p s z| < ε := by
  by_contra! hcon
  have hK := m.hull hs
  choose z hz hy hzε using fun n : ℕ => hcon (1/((n : ℝ)+1)) (by positivity)
  have he := (ray_trace m.geo hs).2.1
  have hx : ∀ n, z n ∈ ext (e.trace s) := fun n => by
    by_contra hx
    have h1 := hzε n
    rw [DDc,ite_eq_right (he ▸ hx),abs_zero] at h1
    linarith
  have hJ : Tendsto (fun n => ‖J (e.trace s) (z n)‖) atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun ρ hρ => ?_,fun ρ hρ => Eventually.of_forall fun n => ?_⟩
    · obtain ⟨δ,hδ,hδ'⟩ := hK.J_near hρ
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)] with n hn
      obtain ⟨y,hy1,hy2⟩ := hy n
      exact hδ' _ (hx n) ⟨y,hy1,hy2.trans hn⟩
    · exact (mem_punc.1 (hK.J_mem (hx n))).1.trans hρ
  have h1 := DC_tendsto S m hℓc hℓ0 hℓa p hq0 hs (u := fun _ => s) (fun _ => hs) tendsto_const_nhds hx (fun n => (hz n).1) hJ
  obtain ⟨n,hn⟩ := (h1.abs.eventually (gt_mem_nhds (by simpa using hε : |(0:ℝ)| < ε))).exists
  have h2 := hzε n
  rw [DDc,ite_eq_left (he ▸ hx n)] at h2
  exact absurd hn (not_lt.2 h2)

/-- The mean of the image ray, read in the image chart. -/
theorem mean_c' (p : Seed) (hq0 : 0 < p.q) {s : ℝ} (hs : s ≤ T) (hb : e.hasBanks p s) {z : ℂ} (hz : z ∈ points V)
    (hK : z ∉ f '' e.trace s) :
    g z ∈ points U \ e.trace s ∧ (imgRay f a h e T).mean p (clk f e s) z =
      e.mean p s (g z) + chartAdd g a ℓ p z + DDc f g a ℓ h e T p s (g z) := by
  have hgK : g z ∉ e.trace s := fun h1 => hK ⟨g z,h1,S.c.fg hz⟩
  refine ⟨⟨S.c.gmem hz,hgK⟩,?_⟩
  have h1 := mean_c S m hℓc hℓ0 hℓa p hq0 hs hb (S.c.gmem hz) hgK
  rwa [S.c.fg hz] at h1

theorem banks_c (p : Seed) (hq0 : 0 < p.q) {s : ℝ} (hs : s ≤ T) (hb : e.hasBanks p s) :
    (imgRay f a h e T).hasBanks p (clk f e s) := by
  have hKI := hullI S m hs
  have htr := img_trace S m hs (a := a) (h := h)
  have hgeo := geo_img S m
  have hct := clk_le S m hs
  have hin : ∀ z ∈ (imgRay f a h e T).outside (clk f e s), z ∉ (imgRay f a h e T).exterior (clk f e s) → z ∈ points V := by
    intro z _ hx
    rw [(ray_trace hgeo hct).2.1,htr] at hx
    exact S.cl'.level.sub (S.cl'.level.compl_ext (m.sC' hs) hx)
  constructor
  · intro z hz
    by_cases hzV : z ∈ points V
    · have hzK : z ∉ f '' e.trace s := by rw [← htr]; exact hz
      have h0 := (mean_c' S m hℓc hℓ0 hℓa p hq0 hs hb hzV hzK).1
      have h1 := ((harm_g S hb.1 hzV h0.2).add (chart_harm S hℓc hℓa p z hzV)).add
        (harm_g S (DDc_harm S m hℓc hℓ0 hℓa p hs) hzV h0)
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 h1
      filter_upwards [(S.c.oV.sdiff hKI.comp.isClosed).mem_nhds ⟨hzV,hzK⟩] with x hx
      rw [(mean_c' S m hℓc hℓ0 hℓa p hq0 hs hb hx.1 hx.2).2]
      rfl
    · have hx : z ∈ (imgRay f a h e T).exterior (clk f e s) := by_contra fun h1 => hzV (hin z hz h1)
      rw [(ray_trace hgeo hct).2.1] at hx
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (extMean_harmonic_gen hgeo hct p z hx)
      filter_upwards [(hull_trace hgeo hct).isOpen_ext.mem_nhds hx] with x hx'
      exact ite_eq_left (by rw [(ray_trace hgeo hct).2.1]; exact hx')
  · rintro z ⟨hz,hx⟩
    have hzV := hin z hz hx
    have hzK : z ∉ f '' e.trace s := by rw [← htr]; exact hz
    obtain ⟨h0,h1⟩ := mean_c' S m hℓc hℓ0 hℓa p hq0 hs hb hzV hzK
    have hgx : g z ∉ e.exterior s := fun h2 => hx (by
      have := (mem_img S m hs (S.c.gmem hzV) (a := a) (h := h)).2 h2
      rwa [S.c.fg hzV] at this)
    have h2 := bank_c S m hℓc hℓ0 hℓa p hq0 hs (S.c.gmem hzV) h0.2 hgx (hb.2 (g z) ⟨h0.2,hgx⟩)
    rw [S.c.fg hzV] at h2
    rw [h1,DDc,ite_eq_right hgx,add_zero]
    exact h2

/-- The potential of the harmonic correction. -/
theorem green_c (hU : LQGMetric.ZBAdmissible U) (p : Seed) (hq0 : 0 < p.q) {s : ℝ} (hs : s ≤ T) {ψ : ℂ → ℝ}
    (hψ : plateau (e.trace s) U ψ 1) {S₂ : Test U}
    (hS₂ : ∀ z, S₂ z = (e.trace s)ᶜ.indicator (fun z => -negLap (ψ*DDc f g a ℓ h e T p s) z) z)
    (φ : Test U) (hφ : tsupport (φ : ℂ → ℝ) ⊆ points U \ e.trace s) :
    greenCov (points U \ e.trace s) S₂ φ = -∫ z, ψ z*DDc f g a ℓ h e T p s z*φ z := by
  have hK := (m.hull hs).comp
  have hD := DDc_harm S m hℓc hℓ0 hℓa p hs
  set w : ℂ → ℝ := fun z => 0 + (-1)*(ψ*DDc f g a ℓ h e T p s) z
  have hc0 : ∀ z ∉ e.trace s, ContDiffAt ℝ sm (ψ*DDc f g a ℓ h e T p s) z := fun z hz => smooth_cut hD hψ hz
  have hw : ∀ z ∈ sv U (e.trace s) hK.isClosed, ContDiffAt ℝ sm w z := fun z hz =>
    contDiffAt_const.add (contDiffAt_const.mul (hc0 z hz.2))
  have hS : ∀ z ∈ sv U (e.trace s) hK.isClosed, S₂ z = negLap w z := fun z hz => by
    rw [hS₂,indicator_of_mem (show z ∈ (e.trace s)ᶜ from hz.2),
      negLap_add_smul (f := fun _ => 0) contDiffAt_const ((hc0 z hz.2).of_le (by simp)),
      negLap_harmonic (InnerProductSpace.harmonicOnNhd_const (0:ℝ) z (mem_univ z))]
    ring
  obtain ⟨B,hB⟩ := hψ.2.1.exists_bound_of_continuousOn (f := ψ) hψ.1.continuous.continuousOn
  have hBψ : ∀ z, |ψ z| ≤ max B 1 := fun z => by
    by_cases hz : z ∈ tsupport ψ
    · exact (hB z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz,abs_zero]; exact zero_le_one.trans (le_max_right _ _)
  have hB1 : 0 < max B 1 := one_pos.trans_le (le_max_right _ _)
  have hc : ∀ ε > 0, ∃ Q, IsCompact Q ∧ Q ⊆ (sv U (e.trace s) hK.isClosed : Set ℂ) ∧
      ∀ z ∈ sv U (e.trace s) hK.isClosed, ε ≤ |w z| → z ∈ Q := by
    intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ := DDc_small S m hℓc hℓ0 hℓa p hq0 hs (ε := ε/max B 1) (by positivity)
    refine ⟨tsupport ψ ∩ {z | δ ≤ Metric.infDist z (e.trace s)},
      hψ.2.1.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _)),fun z hz => ⟨hψ.2.2.1 hz.1,fun hzK => ?_⟩,
      fun z hz hzw => ⟨by_contra fun h1 => ?_,?_⟩⟩
    · have h1 : δ ≤ Metric.infDist z (e.trace s) := hz.2
      rw [Metric.infDist_zero_of_mem hzK] at h1; linarith
    · have h2 : w z = 0 := by
        show 0 + (-1)*(ψ z*_) = 0
        rw [image_eq_zero_of_notMem_tsupport h1]; ring
      rw [h2,abs_zero] at hzw; linarith
    · by_contra hcon
      obtain ⟨y,hy,hzy⟩ := (Metric.infDist_lt_iff ⟨0,mem_insert _ _⟩).1 (not_le.1 hcon)
      have h2 := hδ' z hz ⟨y,hy,hzy⟩
      have h3 : |w z| = |ψ z| * |DDc f g a ℓ h e T p s z| := by
        show |0 + (-1)*(ψ z*DDc f g a ℓ h e T p s z)| = _
        rw [zero_add,neg_one_mul,abs_neg,abs_mul]
      rw [h3] at hzw
      have h4 : |ψ z| * |DDc f g a ℓ h e T p s z| ≤ max B 1 * |DDc f g a ℓ h e T p s z| := mul_le_mul_of_nonneg_right (hBψ z) (abs_nonneg _)
      have h5 := (lt_div_iff₀ hB1).1 h2
      linarith [mul_comm (max B 1) |DDc f g a ℓ h e T p s z|]
  have h1 := green_vanish hw hc hU (sv_le hK.isClosed) hS φ hφ
  refine h1.trans ?_
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show (0 + (-1)*(ψ z*DDc f g a ℓ h e T p s z))*φ z = -(ψ z*DDc f g a ℓ h e T p s z*φ z)
  ring

/-- **Grounded fields are transported.** -/
theorem grounded_c (hU : LQGMetric.ZBAdmissible U) {m₀ : ℂ → ℝ} (hm : Harmonic (points U) m₀) (p : Seed) (hq0 : 0 < p.q)
    {s : ℝ} (hs : s ≤ T) {M : Fld U} (hM : e.grounded p m₀ s M) :
    (imgRay f a h e T).grounded p (meanN g (chartAdd g a ℓ p) m₀) (clk f e s) (pullAdd V g (chartAdd g a ℓ p) M) := by
  have hKU := S.cl.KU (m.sC hs)
  have hK := (m.hull hs).comp.isClosed
  have hK' := (hullI S m hs).comp.isClosed
  have htr := img_trace S m hs (a := a) (h := h)
  have hb := hM.1
  have hbI := banks_c S m hℓc hℓ0 hℓa p hq0 hs hb
  have hχ := chart_harm S hℓc hℓa p
  have hχc : ContinuousOn (chartAdd g a ℓ p) (points V) := fun z hz =>
    (HarmonicAt.analyticAt (hχ z hz)).continuousAt.continuousWithinAt
  refine ⟨hbI,fun ψ' hψ' φ' hφ' => ?_⟩
  have hKK : ∀ z ∈ points V, g z ∈ e.trace s ↔ z ∈ f '' e.trace s := fun z hz =>
    ⟨fun h1 => ⟨g z,h1,S.c.fg hz⟩,fun ⟨y,hy,hyz⟩ => by rw [← hyz,S.c.gf (hKU hy)]; exact hy⟩
  have hhI : Harmonic (points V \ f '' e.trace s) ((imgRay f a h e T).mean p (clk f e s) - meanN g (chartAdd g a ℓ p) m₀) := fun z hz =>
    (hbI.1 z (by show z ∉ PlaneRay.trace _ _; rw [htr]; exact hz.2)).sub (meanN_harm S.c hm hχ z hz.1)
  rw [htr] at hψ'
  replace hφ' : tsupport (φ' : ℂ → ℝ) ⊆ points V \ f '' e.trace s := by rw [← htr]; exact hφ'
  show pullAdd V g (chartAdd g a ℓ p) M φ' = against _ φ' + greenCov (points V \ (imgRay f a h e T).trace (clk f e s))
    ((((imgRay f a h e T).trace (clk f e s))ᶜ).indicator _) φ'
  rw [htr]
  have hD := DDc_harm S m hℓc hℓ0 hℓa p hs
  have hq : Harmonic (points U \ e.trace s) (e.mean p s - m₀) := fun z hz => (hb.1 z hz.2).sub (hm z hz.1)
  set ψ := (points U).indicator (fun z => ψ' (f z)) with hψd
  have hψ : plateau (e.trace s) U ψ 1 := plateau_pull S hKU hψ'
  have hψg : ∀ z ∈ points V, ψ (g z) = ψ' z := fun z hz => by
    rw [hψd,indicator_of_mem (S.c.gmem hz),S.c.fg hz]
  obtain ⟨φ,hφp,hφs⟩ := push_exists S φ'
  have hφ : tsupport (φ : ℂ → ℝ) ⊆ points U \ e.trace s := fun y hy => by
    obtain ⟨z,hz,rfl⟩ := hφs hy
    exact ⟨S.c.gmem (hφ' hz).1,mt (hKK z (hφ' hz).1).1 (hφ' hz).2⟩
  obtain ⟨S₁,hS₁⟩ := exists_src hK hq hψ
  obtain ⟨S₂,hS₂⟩ := exists_src hK hD hψ
  obtain ⟨S',hS'⟩ := exists_src hK' hhI hψ'
  have hmean : ∀ z ∈ points V \ f '' e.trace s, ((imgRay f a h e T).mean p (clk f e s) - meanN g (chartAdd g a ℓ p) m₀) z =
      (e.mean p s - m₀) (g z) + DDc f g a ℓ h e T p s (g z) := fun z hz => by
    show (imgRay f a h e T).mean p (clk f e s) z - (m₀ (g z) + chartAdd g a ℓ p z) = e.mean p s (g z) - m₀ (g z) + _
    rw [(mean_c' S m hℓc hℓ0 hℓa p hq0 hs hb hz.1 hz.2).2]; ring
  have hpush : IsPush g V S' (S₁+S₂ : Test U) := by
    refine ⟨fun y hy => ?_,fun z hz => ?_⟩
    · rw [S.c.gbij.image_eq] at hy
      show S₁ y + S₂ y = 0
      rw [image_eq_zero_of_notMem_tsupport fun h1 => hy (S₁.tsupport_subset h1),
        image_eq_zero_of_notMem_tsupport fun h1 => hy (S₂.tsupport_subset h1),add_zero]
    · show (S₁ (g z) + S₂ (g z))*_ = _
      rw [hS₁,hS₂,hS']
      by_cases hzK : z ∈ f '' e.trace s
      · have h1 := (hKK z hz).2 hzK
        rw [indicator_of_notMem (show g z ∉ (e.trace s)ᶜ from not_not.2 h1),
          indicator_of_notMem (show g z ∉ (e.trace s)ᶜ from not_not.2 h1),
          indicator_of_notMem (show z ∉ (f '' e.trace s)ᶜ from not_not.2 hzK)]
        ring
      · have h1 := mt (hKK z hz).1 hzK
        rw [indicator_of_mem (show z ∈ (f '' e.trace s)ᶜ from hzK),indicator_of_mem (show g z ∈ (e.trace s)ᶜ from h1),
          indicator_of_mem (show g z ∈ (e.trace s)ᶜ from h1)]
        have h2 := negLap_comp (A := sv U _ hK) S.c.oV (w := fun x => (ψ*(e.mean p s - m₀)) x + 1*(ψ*DDc f g a ℓ h e T p s) x)
          (fun x hx => (smooth_cut hq hψ hx.2).add (contDiffAt_const.mul (smooth_cut hD hψ hx.2))) S.c.gd hz ⟨S.c.gmem hz,h1⟩
        rw [negLap_add_smul ((smooth_cut hq hψ h1).of_le (by simp)) ((smooth_cut hD hψ h1).of_le (by simp))] at h2
        have h3 : ψ'*((imgRay f a h e T).mean p (clk f e s) - meanN g (chartAdd g a ℓ p) m₀) =ᶠ[𝓝 z]
            fun x => (ψ*(e.mean p s - m₀)) (g x) + 1*(ψ*DDc f g a ℓ h e T p s) (g x) := by
          filter_upwards [(S.c.oV.sdiff hK').mem_nhds ⟨hz,hzK⟩] with x hx
          show ψ' x*_ = ψ (g x)*_ + 1*(ψ (g x)*_)
          rw [hmean x hx,hψg x hx.1]; ring
        rw [N22_1Fin.negLap_congr h3,h2]; ring
  have hgr : greenCov (points U \ e.trace s) (S₁+S₂ : Test U) φ = greenCov (points V \ f '' e.trace s) S' φ' :=
    green_push S.c.gd S.c.gbij hK hK' hKK hpush hφp
  have hadd := greenCov_add_left hU (sv_le hK) S₁ S₂ φ
  have hDD := green_c S m hℓc hℓ0 hℓa hU p hq0 hs hψ hS₂ φ hφ
  have h1 := hM.2 ψ hψ φ hφ
  have e1 : (S₁ : ℂ → ℝ) = e.sourceTerm p s m₀ ψ := funext hS₁
  have e2 : (S' : ℂ → ℝ) = _ := funext hS'
  rw [← e2,← hgr,hφp.apply S.c.gd S.c.gbij.injOn S.c.gbij.mapsTo hχc M,h1,← e1]
  change _ = _ + greenCov (points (sv U _ hK)) _ _
  rw [hadd]
  change _ + greenCov (points U \ e.trace s) _ _ + _ = _ + (greenCov (points U \ e.trace s) _ _ + greenCov (points U \ e.trace s) _ _)
  rw [hDD]
  have hI := hφp.integral S.c.gd S.c.gbij.injOn S.c.gbij.mapsTo
  unfold against
  rw [hI,hI]
  have c1 : ∀ z ∈ tsupport (φ' : ℂ → ℝ), ContinuousAt (fun z => (m₀ + ψ*(e.mean p s - m₀)) (g z)) z := fun z hz => by
    have h2 := (hφ' hz).1
    have h3 : g z ∈ points U \ e.trace s := ⟨S.c.gmem h2,mt (hKK z h2).1 (hφ' hz).2⟩
    have hgc := (S.c.gd.differentiableAt (S.c.oV.mem_nhds h2)).continuousAt
    exact ContinuousAt.comp (g := m₀ + ψ*(e.mean p s - m₀)) (((HarmonicAt.analyticAt (hm _ h3.1)).continuousAt).add
      (smooth_cut hq hψ h3.2).continuousAt) hgc
  have c2 : ∀ z ∈ tsupport (φ' : ℂ → ℝ), ContinuousAt (fun z => ψ (g z)*DDc f g a ℓ h e T p s (g z)) z := fun z hz => by
    have h2 := (hφ' hz).1
    have hgc := (S.c.gd.differentiableAt (S.c.oV.mem_nhds h2)).continuousAt
    exact ContinuousAt.comp (g := ψ*DDc f g a ℓ h e T p s) (smooth_cut hD hψ (mt (hKK z h2).1 (hφ' hz).2)).continuousAt hgc
  have c3 : ∀ z ∈ tsupport (φ' : ℂ → ℝ), ContinuousAt (chartAdd g a ℓ p) z := fun z hz =>
    hχc.continuousAt (S.c.oV.mem_nhds (hφ' hz).1)
  have i1 := integrable_mul_test φ' c1
  have i2 := integrable_mul_test φ' c2
  have i3 := integrable_mul_test φ' c3
  have e3 : ∫ z, (meanN g (chartAdd g a ℓ p) m₀ + ψ'*((imgRay f a h e T).mean p (clk f e s) - meanN g (chartAdd g a ℓ p) m₀)) z*φ' z =
      (∫ z, (m₀ + ψ*(e.mean p s - m₀)) (g z)*φ' z) + (∫ z, ψ (g z)*DDc f g a ℓ h e T p s (g z)*φ' z) + ∫ z, chartAdd g a ℓ p z*φ' z := by
    have i12 : Integrable (fun z => (m₀ + ψ*(e.mean p s - m₀)) (g z)*φ' z + ψ (g z)*DDc f g a ℓ h e T p s (g z)*φ' z) := i1.add i2
    rw [← integral_add i1 i2,← integral_add i12 i3]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport (φ' : ℂ → ℝ)
    · show (m₀ (g z) + chartAdd g a ℓ p z + ψ' z*_)*φ' z = (m₀ (g z) + ψ (g z)*_)*φ' z + ψ (g z)*_*φ' z + chartAdd g a ℓ p z*φ' z
      rw [hmean z (hφ' hz),hψg z (hφ' hz).1]; ring
    · have : φ' z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp only [this,mul_zero,Pi.add_apply,add_zero]
  rw [e3]; ring

end IGBlueprint.PrintedIV.P10bChart
