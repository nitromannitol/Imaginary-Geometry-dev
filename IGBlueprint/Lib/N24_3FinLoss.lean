import IGBlueprint.Lib.N24_3FinBank

/-! # Node 24.3: the mean on the closed-off banks

A point which is closed off by the ray is closed off by the image ray at the image time
(`loss_img`). There the difference of the means vanishes, so the mean of the image ray is the
image of the mean plus the harmonic correction `DD`, which is zero on the closed-off part and
tends to zero at the trace (`mean_img`, `DD_harmonic`, `DD_small`, `banks_img`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate Classical

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)
open IGBlueprint.Lib.N22_1Fin (starts_exterior exterior_anti bddAbove_exterior loss_le ne_zero_of_outside)

theorem Hull.isOpen_pocket {K : Set ℂ} (h : Hull K) : IsOpen (Kᶜ \ ext K) := by
  have hV : IsOpen (unboundedComp K) := (h.isClosed_pt.isOpen_compl).connectedComponentIn
  exact N21_3.isOpen_compl_diff_planePart h.comp.isClosed hV

section Ray
variable {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T)
include hg

theorem mem_ext_of_lt {s t : ℝ} (_hs : s ≤ T) {z : ℂ} (hz : z ∈ e.outside s) (_hx : z ∉ e.exterior s)
    (ht : t < e.loss z) : z ∈ e.exterior t := by
  obtain ⟨t₀,ht₀⟩ := starts_exterior hg.1 (ne_zero_of_outside hz)
  obtain ⟨u,hu,htu⟩ := exists_lt_of_lt_csSup ⟨t₀,ht₀ t₀ le_rfl⟩ ht
  exact exterior_anti e htu.le hu

/-- At the loss time the point is not in the exterior. -/
theorem notMem_loss {s : ℝ} (hs : s ≤ T) {z : ℂ} (hz : z ∈ e.outside s) (hx : z ∉ e.exterior s) :
    z ∉ ext (e.trace (e.loss z)) := by
  intro hmem
  have h1 := loss_le hg.1 (ne_zero_of_outside hz) hx
  have hlt : e.loss z < s := by
    refine lt_of_le_of_ne h1 fun h2 => hx ?_
    rw [(ray_trace hg hs).2.1,← h2]; exact hmem
  have hpos : 0 < s - e.loss z := sub_pos.2 hlt
  set u : ℕ → ℝ := fun n => e.loss z + (s - e.loss z)/((n : ℝ)+1) with hu
  have hus : ∀ n, u n ≤ s := fun n => by
    have : (s - e.loss z)/((n : ℝ)+1) ≤ s - e.loss z := div_le_self hpos.le (by linarith [n.cast_nonneg (α := ℝ)])
    simp only [hu]; linarith
  have hut : Tendsto u atTop (𝓝 (e.loss z)) := by
    have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (s - e.loss z)
    have h4 := h3.const_add (e.loss z)
    rw [mul_zero,add_zero] at h4
    exact h4.congr fun n => by simp only [hu]; ring
  obtain ⟨n,hn⟩ := ((J_tendsto (fun n => hull_trace hg ((hus n).trans hs)) (hull_trace hg (h1.trans hs))
    (hconv_trace hg (h1.trans hs) (fun n => (hus n).trans hs) hut) hmem (u := fun _ => z) tendsto_const_nhds).1).exists
  have h5 : z ∈ e.exterior (u n) := by rw [(ray_trace hg ((hus n).trans hs)).2.1]; exact hn
  have h6 : u n ≤ e.loss z := le_csSup (bddAbove_exterior hx) h5
  have h7 : 0 < (s - e.loss z)/((n : ℝ)+1) := by positivity
  simp only [hu] at h6; linarith

/-- The point reaches the circle at its loss time. -/
theorem J_loss {s : ℝ} (hs : s ≤ T) {z : ℂ} (hz : z ∈ e.outside s) (hx : z ∉ e.exterior s) {u : ℕ → ℝ}
    (hu : ∀ n, u n < e.loss z) (hlim : Tendsto u atTop (𝓝 (e.loss z))) :
    Tendsto (fun n => ‖J (e.trace (u n)) z‖) atTop (𝓝 1) := by
  have hls := (loss_le hg.1 (ne_zero_of_outside hz) hx).trans hs
  have huT : ∀ n, u n ≤ T := fun n => (hu n).le.trans hls
  have hzu : ∀ t < e.loss z, z ∈ ext (e.trace t) := fun t ht => by
    rw [← (ray_trace hg (ht.le.trans hls)).2.1]; exact mem_ext_of_lt hg hs hz hx ht
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  set t₀ := e.loss z - 1
  have ht₀ : t₀ < e.loss z := sub_one_lt _
  have h0 := (hull_trace hg (ht₀.le.trans hls)).J_mem (hzu _ ht₀)
  obtain ⟨w,hw,ψ,hψ,hwt⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := fun n => J (e.trace (u (ns n))) z)
    (fun n => ball_subset_closedBall ((hull_trace hg (huT _)).J_mem (hzu _ (hu _))).1)
  refine ⟨ψ,?_⟩
  have hN : Tendsto (fun n => ns (ψ n)) atTop atTop := hns.comp hψ.tendsto_atTop
  have hut := hlim.comp hN
  have hlow : ‖J (e.trace t₀) z‖ ≤ ‖w‖ := by
    refine ge_of_tendsto hwt.norm ?_
    filter_upwards [hut.eventually (lt_mem_nhds ht₀)] with n hn
    exact Hull.norm_J_le (hull_trace hg (ht₀.le.trans hls)) (hull_trace hg (huT _)) (trace_mono e hn.le) (hzu _ (hu _))
  have hw0 : w ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 h0.2).trans_le hlow)
  have hw1 : ‖w‖ = 1 := by
    refine le_antisymm (by simpa using hw) (not_lt.1 fun hlt => ?_)
    have hwp : w ∈ (puncDisc : Set ℂ) := mem_punc.2 ⟨hlt,hw0⟩
    have h2 := F_tendsto (fun n => hull_trace hg (huT (ns (ψ n)))) (hull_trace hg hls)
      (hconv_trace hg hls (fun n => huT _) hut) hwp hwt
    have h3 : F (e.trace (e.loss z)) w = z := by
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => ?_)
      exact ((hull_trace hg (huT (ns (ψ n)))).F_J (hzu _ (hu _))).symm
    have h4 := (hull_trace hg hls).F_mem hwp
    rw [h3] at h4
    exact notMem_loss hg hs hz hx h4
  rw [← hw1]; exact hwt.norm

end Ray

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
  (S : Setup U V f g a C O h C' O' h') {e : PlaneRay} {T : ℝ} (m : Emb f C C' e T)
include S m

theorem mem_img {s : ℝ} (hs : s ≤ T) {z : ℂ} (hzU : z ∈ U) :
    f z ∈ (imgRay f a h e T).exterior (clk f e s) ↔ z ∈ e.exterior s := by
  rw [(ray_trace (geo_img S m) (clk_le S m hs)).2.1,img_trace S m hs,(ray_trace m.geo hs).2.1]
  exact S.c.ext_iff (m.hull hs) (S.cl.KU (m.sC hs)) hzU

theorem mem_out_img {s : ℝ} (hs : s ≤ T) {z : ℂ} (hzU : z ∈ U) :
    f z ∈ (imgRay f a h e T).outside (clk f e s) ↔ z ∈ e.outside s := by
  show f z ∉ (imgRay f a h e T).trace _ ↔ z ∉ e.trace s
  rw [img_trace S m hs,S.c.bij.injOn.mem_image_iff (S.cl.KU (m.sC hs)) hzU]

theorem loss_img {s : ℝ} (hs : s ≤ T) {z : ℂ} (hzU : z ∈ U) (hz : z ∈ e.outside s) (hx : z ∉ e.exterior s) :
    (imgRay f a h e T).loss (f z) = clk f e (e.loss z) := by
  have hls := loss_le m.geo.1 (ne_zero_of_outside hz) hx
  have hx' : f z ∉ (imgRay f a h e T).exterior (clk f e s) := mt (mem_img S m hs hzU).1 hx
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ (fun r hr => ?_) (fun r hr => ?_)
  · have h1 : e.loss z - 1 < e.loss z := sub_one_lt _
    exact ⟨_,(mem_img S m (h1.le.trans (hls.trans hs)) hzU).2 (mem_ext_of_lt m.geo hs hz hx h1)⟩
  · have h1 : r ≤ clk f e s := le_of_not_gt fun h2 => hx' (exterior_anti _ h2.le hr)
    obtain ⟨t,ht,rfl⟩ := exists_clk S m (h1.trans (clk_le S m hs))
    have h2 : t ≤ e.loss z := le_csSup (bddAbove_exterior hx) ((mem_img S m ht hzU).1 hr)
    exact (clk_strict S m).monotoneOn ht (hls.trans hs) h2
  · obtain ⟨t,ht,rfl⟩ := exists_clk S m (hr.le.trans (clk_le S m (hls.trans hs)))
    have h2 : t < e.loss z := (clk_strict S m).lt_iff_lt ht (hls.trans hs) |>.1 hr
    have h3 : (t+e.loss z)/2 < e.loss z := by linarith
    have h4 : (t+e.loss z)/2 ≤ T := h3.le.trans (hls.trans hs)
    exact ⟨_,(mem_img S m h4 hzU).2 (mem_ext_of_lt m.geo hs hz hx h3),clk_strict S m ht h4 (by linarith)⟩

/-- The limit from the open side at the loss time. -/
theorem bank_tendsto {p : Seed} (hp : Flat p) {s : ℝ} (hs : s ≤ T) {z : ℂ} (hzU : z ∈ U) (hz : z ∈ e.outside s)
    (hx : z ∉ e.exterior s) {L : ℝ} (hL : Tendsto (fun t => e.extMean p t z) (𝓝[<] (e.loss z)) (𝓝 L)) :
    Tendsto (fun r => (imgRay f a h e T).extMean p r (f z)) (𝓝[<] ((imgRay f a h e T).loss (f z)))
      (𝓝 (L - p.σ*a (f z))) := by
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
  have h3 := DM_tendsto S m hp hls htT htt (z := fun _ => z) (fun n => by
    rw [← (ray_trace m.geo (htT n)).2.1]; exact mem_ext_of_lt m.geo hs hz hx (htl n)) (fun _ => hzU)
    (J_loss m.geo hs hz hx htl htt)
  have h4 := (h3.add h2).sub_const (p.σ*a (f z))
  rw [zero_add] at h4
  refine h4.congr fun n => ?_
  show DM f a h e T p (t n) z + e.extMean p (t n) z - _ = (imgRay f a h e T).extMean p (r (n+N)) (f z)
  rw [DM,hct]; ring

/-- The harmonic correction of the mean. -/
def DD (f : ℂ → ℂ) (a : ℂ → ℝ) (h : ℝ) (e : PlaneRay) (T : ℝ) (p : Seed)
    (s : ℝ) (z : ℂ) : ℝ := if z ∈ e.exterior s then DM f a h e T p s z else 0

theorem mean_img {p : Seed} (hp : Flat p) {s : ℝ} (hs : s ≤ T) (hb : e.hasBanks p s) {z : ℂ} (hzU : z ∈ U)
    (hz : z ∈ e.outside s) :
    (imgRay f a h e T).mean p (clk f e s) (f z) = e.mean p s z - p.σ*a (f z) + DD f a h e T p s z := by
  unfold PlaneRay.mean DD
  by_cases hx : z ∈ e.exterior s
  · rw [ite_eq_left hx,ite_eq_left hx,ite_eq_left ((mem_img S m hs hzU).2 hx),DM]; ring
  · rw [ite_eq_right hx,ite_eq_right hx,ite_eq_right (mt (mem_img S m hs hzU).1 hx)]
    have h1 := hb.2 z ⟨hz,hx⟩
    rw [(bank_tendsto S m hp hs hzU hz hx h1).limUnder_eq,PlaneRay.mean,ite_eq_right hx,add_zero]

theorem DD_harmonic {p : Seed} (hp : Flat p) {s : ℝ} (hs : s ≤ T) :
    Harmonic (U \ e.trace s) (DD f a h e T p s) := fun z hz => by
  have he := (ray_trace m.geo hs).2.1
  by_cases hx : z ∈ ext (e.trace s)
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (DM_harmonic S m hp hs z ⟨hx,hz.1⟩)
    filter_upwards [(m.hull hs).isOpen_ext.mem_nhds hx] with w hw
    exact ite_eq_left (he ▸ hw)
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (N21_3.harmonicAt_const 0 z)
    filter_upwards [(m.hull hs).isOpen_pocket.mem_nhds ⟨hz.2,hx⟩] with w hw
    exact ite_eq_right (he ▸ hw.2)

theorem DD_small {p : Seed} (hp : Flat p) {s : ℝ} (hs : s ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ U \ e.trace s, (∃ y ∈ e.trace s, dist z y < δ) → |DD f a h e T p s z| < ε := by
  by_contra! hcon
  have hK := m.hull hs
  choose z hz hy hzε using fun n : ℕ => hcon (1/((n : ℝ)+1)) (by positivity)
  have he := (ray_trace m.geo hs).2.1
  have hx : ∀ n, z n ∈ ext (e.trace s) := fun n => by
    by_contra hx
    have h1 := hzε n
    rw [DD,ite_eq_right (he ▸ hx),abs_zero] at h1
    linarith
  have hJ : Tendsto (fun n => ‖J (e.trace s) (z n)‖) atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun ρ hρ => ?_,fun ρ hρ => Eventually.of_forall fun n => ?_⟩
    · obtain ⟨δ,hδ,hδ'⟩ := hK.J_near hρ
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)] with n hn
      obtain ⟨y,hy1,hy2⟩ := hy n
      exact hδ' _ (hx n) ⟨y,hy1,hy2.trans hn⟩
    · exact (mem_punc.1 (hK.J_mem (hx n))).1.trans hρ
  have h1 := DM_tendsto S m hp hs (u := fun _ => s) (fun _ => hs) tendsto_const_nhds hx (fun n => (hz n).1) hJ
  obtain ⟨n,hn⟩ := (h1.abs.eventually (gt_mem_nhds (by simpa using hε : |(0:ℝ)| < ε))).exists
  have h2 := hzε n
  rw [DD,ite_eq_left (he ▸ hx n)] at h2
  exact absurd hn (not_lt.2 h2)

end IGBlueprint.Lib.N24_3Fin
