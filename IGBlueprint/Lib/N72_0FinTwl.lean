import IGBlueprint.Lib.N72_0FinTwb
import IGBlueprint.Lib.N24_3FinLoss

/-!
# Node 72.0: the mean on the closed-off banks, any seed

As `N24_3FinLoss`: `mean_img`, `DD_harmonic`, `DD_small`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real ComplexConjugate Classical

namespace IGBlueprint.Lib.N72_0Fin.Cov

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin hiding chartTerm_eq extMean_eq extMean_harmonic DM DM_harmonic DM_eq DM_tendsto bank_tendsto DD mean_img DD_harmonic DD_small
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)
open IGBlueprint.Lib.N22_1Fin (starts_exterior exterior_anti bddAbove_exterior loss_le ne_zero_of_outside)

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ} {ℓ : ℂ → ℂ}
  (R : Src U V f g a C O h C' O' h' ℓ) {e : PlaneRay} {T : ℝ} (m : Emb f C C' e T)
include R m

/-- The limit from the open side at the loss time. -/
theorem bank_tendsto (p : Seed) {s : ℝ} (hs : s ≤ T) {z : ℂ} (hzU : z ∈ U) (hz : z ∈ e.outside s)
    (hx : z ∉ e.exterior s) {L : ℝ} (hL : Tendsto (fun t => e.extMean p t z) (𝓝[<] (e.loss z)) (𝓝 L)) :
    Tendsto (fun r => (imgRay f a h e T).extMean p r (f z)) (𝓝[<] ((imgRay f a h e T).loss (f z)))
      (𝓝 (L - cor p a ℓ g (f z))) := by
  have hls := (loss_le m.geo.1 (ne_zero_of_outside hz) hx).trans hs
  rw [loss_img R.S m hs hzU hz hx]
  refine tendsto_of_seq_tendsto fun r hr => ?_
  rw [tendsto_nhdsWithin_iff] at hr
  obtain ⟨hr1,hr2⟩ := hr
  obtain ⟨N,hN⟩ := hr2.exists_forall_of_atTop
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  have hrlt : ∀ n, r (n+N) < clk f e (e.loss z) := fun n => hN _ (Nat.le_add_left _ _)
  set t : ℕ → ℝ := fun n => back f e T (r (n+N))
  have htT : ∀ n, t n ≤ T := fun n => back_le R.S m _
  have hct : ∀ n, clk f e (t n) = r (n+N) := fun n => by
    rw [clk_back R.S m,min_eq_left ((hrlt n).le.trans (clk_le R.S m hls))]
  have htl : ∀ n, t n < e.loss z := fun n => (clk_strict R.S m).lt_iff_lt (htT n) hls |>.1 (by rw [hct]; exact hrlt n)
  have htt : Tendsto t atTop (𝓝 (e.loss z)) := by
    have h1 := ((back_cont R.S m).tendsto (clk f e (e.loss z))).comp (hr1.comp (tendsto_add_atTop_nat N))
    rwa [back_clk R.S m hls] at h1
  have h2 := hL.comp (tendsto_nhdsWithin_iff.2 ⟨htt,Eventually.of_forall htl⟩)
  have h3 := DM_tendsto R m p hls htT htt (z := fun _ => z) (fun n => by
    rw [← (ray_trace m.geo (htT n)).2.1]; exact mem_ext_of_lt m.geo hs hz hx (htl n)) (fun _ => hzU)
    (J_loss m.geo hs hz hx htl htt)
  have h4 := (h3.add h2).sub_const (cor p a ℓ g (f z))
  rw [zero_add] at h4
  refine h4.congr fun n => ?_
  show DM f a (cor p a ℓ g) h e T p (t n) z + e.extMean p (t n) z - _ = (imgRay f a h e T).extMean p (r (n+N)) (f z)
  rw [DM,hct]; ring

/-- The harmonic correction of the mean. -/
def DD (f : ℂ → ℂ) (a κ : ℂ → ℝ) (h : ℝ) (e : PlaneRay) (T : ℝ) (p : Seed)
    (s : ℝ) (z : ℂ) : ℝ := if z ∈ e.exterior s then DM f a κ h e T p s z else 0

theorem mean_img (p : Seed) {s : ℝ} (hs : s ≤ T) (hb : e.hasBanks p s) {z : ℂ} (hzU : z ∈ U)
    (hz : z ∈ e.outside s) :
    (imgRay f a h e T).mean p (clk f e s) (f z) = e.mean p s z - cor p a ℓ g (f z) + DD f a (cor p a ℓ g) h e T p s z := by
  unfold PlaneRay.mean DD
  by_cases hx : z ∈ e.exterior s
  · rw [ite_eq_left hx,ite_eq_left hx,ite_eq_left ((mem_img R.S m hs hzU).2 hx),DM]; ring
  · rw [ite_eq_right hx,ite_eq_right hx,ite_eq_right (mt (mem_img R.S m hs hzU).1 hx)]
    have h1 := hb.2 z ⟨hz,hx⟩
    rw [(bank_tendsto R m p hs hzU hz hx h1).limUnder_eq,PlaneRay.mean,ite_eq_right hx,add_zero]

theorem DD_harmonic (p : Seed) {s : ℝ} (hs : s ≤ T) :
    Harmonic (U \ e.trace s) (DD f a (cor p a ℓ g) h e T p s) := fun z hz => by
  have he := (ray_trace m.geo hs).2.1
  by_cases hx : z ∈ ext (e.trace s)
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (DM_harmonic R m p hs z ⟨hx,hz.1⟩)
    filter_upwards [(m.hull hs).isOpen_ext.mem_nhds hx] with w hw
    exact ite_eq_left (he ▸ hw)
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (N21_3.harmonicAt_const 0 z)
    filter_upwards [(m.hull hs).isOpen_pocket.mem_nhds ⟨hz.2,hx⟩] with w hw
    exact ite_eq_right (he ▸ hw.2)

theorem DD_small (p : Seed) {s : ℝ} (hs : s ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ U \ e.trace s, (∃ y ∈ e.trace s, dist z y < δ) → |DD f a (cor p a ℓ g) h e T p s z| < ε := by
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
  have h1 := DM_tendsto R m p hs (u := fun _ => s) (fun _ => hs) tendsto_const_nhds hx (fun n => (hz n).1) hJ
  obtain ⟨n,hn⟩ := (h1.abs.eventually (gt_mem_nhds (by simpa using hε : |(0:ℝ)| < ε))).exists
  have h2 := hzε n
  rw [DD,ite_eq_left (he ▸ hx n)] at h2
  exact absurd hn (not_lt.2 h2)

end IGBlueprint.Lib.N72_0Fin.Cov
