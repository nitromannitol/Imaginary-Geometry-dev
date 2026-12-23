import IGBlueprint.Lib.N63_6FinTip
import IGBlueprint.Lib.N59_1FinTrkLat

/-!
# Node 65.1: the inverse maps shortly before a time

`gap a r T`: the inverse map from the time `r` to the time `T`. It is uniformly close to the identity for `r` close to `T` (`gap_near`). If the
real point `p` of the chart at `t₁` lies over the point `a.η T`, then for `r` close to `T` the map `gap a r t₁` sends one half-disk around `p` into
a small half-disk around `0` (`gap_small`). If a window `V` contains the trace until `T`, up to the hull, then for `r` close to `T` the inverse map at `r`
sends one half-disk around `0` into `V` (`zip_into`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap drv_cont drv_zero zip_eq zip_plate)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (later)
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)

variable {w v : Word} {a : Stage}

/-- The inverse map from the time `r` to the time `T`. -/
def gap (a : Stage) (r T : ℝ≥0) : ℂ → ℂ := fwdMapInv (shiftDrive a.toDrive.realDriver r) ((T:ℝ) - r)

theorem gap_off (h : Reg w a) {r T : ℝ≥0} (hr : r ≤ T) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    gap a r T z ∈ QuantumZipper.H \ fwdHull (shiftDrive a.toDrive.realDriver r) ((T:ℝ) - r) :=
  QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (QuantumZipper.RS.continuous_shiftDrive (drv_cont h) r) (QuantumZipper.RS.shiftDrive_zero _ r)
    (sub_nonneg.2 (NNReal.coe_le_coe.2 hr)) hz

theorem gap_mem (h : Reg w a) {r T : ℝ≥0} (hr : r ≤ T) {z : ℂ} (hz : z ∈ QuantumZipper.H) : gap a r T z ∈ QuantumZipper.H := (gap_off h hr hz).1

theorem gap_zip (h : Reg w a) {r T : ℝ≥0} (hr : r ≤ T) (hT : (T : ℝ≥0∞) ≤ a.life) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    zipMap a T z = zipMap a r (gap a r T z) := by
  rw [zip_eq h hT hz, zip_eq h ((ENNReal.coe_le_coe.2 hr).trans hT) (gap_mem h hr hz)]
  show fwdMapInv _ T z = fwdMapInv _ r _
  rw [gap, ← QuantumZipper.RS.fwdMapInv_add_shift (drv_cont h) (drv_zero h) r.coe_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hr)) hz]
  congr 1; ring

theorem gap_bound (h : Reg w a) {r T : ℝ≥0} (hr : r ≤ T) {M : ℝ}
    (hM : ∀ s ∈ Icc (r:ℝ) T, |a.toDrive.realDriver s - a.toDrive.realDriver r| ≤ M) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    ‖gap a r T z - z‖ ≤ 24*M + 8*Real.sqrt ((T:ℝ) - r) := by
  have hVc := QuantumZipper.RS.continuous_shiftDrive (drv_cont h) r
  have hV0 := QuantumZipper.RS.shiftDrive_zero a.toDrive.realDriver r
  have hu : (0:ℝ) ≤ (T:ℝ) - r := sub_nonneg.2 (NNReal.coe_le_coe.2 hr)
  have h2 := norm_fwdMap_sub_self_le hVc hV0 hu (M := M) (fun s hs => hM (r + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩) (gap_off h hr hz) ⟨hu, le_rfl⟩
  rw [gap, QuantumZipper.RS.fwdMap_fwdMapInv hVc hV0 hu hz, norm_sub_rev] at h2
  exact h2

/-- **The increments shortly before `T` are uniformly close to the identity.** -/
theorem gap_near (h : Reg w a) {T : ℝ≥0} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₂ : ℝ≥0, 0 < t₂ ∧ t₂ < T ∧ ∀ r, t₂ ≤ r → r ≤ T → ∀ z ∈ QuantumZipper.H, ‖gap a r T z - z‖ ≤ ε := by
  have hW := drv_cont h
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, 48 * m + 8 * m ≤ ε := ⟨ε / 56, by positivity, by linarith⟩
  have hev : ∀ᶠ r : ℝ in 𝓝 (T:ℝ), |a.toDrive.realDriver r - a.toDrive.realDriver T| < m ∧ (T : ℝ) - r < m ^ 2 := by
    refine ((hW.tendsto (T:ℝ)).eventually (Metric.ball_mem_nhds _ hm0)).and ?_
    have h1 : Tendsto (fun r : ℝ => (T : ℝ) - r) (𝓝 (T:ℝ)) (𝓝 ((T : ℝ) - T)) := (continuous_const.sub continuous_id).tendsto _
    rw [sub_self] at h1
    exact h1.eventually (gt_mem_nhds (by positivity))
  obtain ⟨r₀, hr₀, hsub⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨0, show (0:ℝ) < T from hT⟩
  obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt hr₀ (show (0:ℝ) < T from hT))
  have ht0 : 0 < t := (le_max_right _ _).trans_lt ht1
  obtain ⟨t, rfl⟩ : ∃ r' : ℝ≥0, t = r' := ⟨t.toNNReal, (Real.coe_toNNReal t ht0.le).symm⟩
  refine ⟨t, NNReal.coe_pos.1 ht0, NNReal.coe_lt_coe.1 ht2, fun r h1 h2 z hz => ?_⟩
  have hrr : r₀ < (r:ℝ) := ((le_max_left _ _).trans_lt ht1).trans_le (NNReal.coe_le_coe.2 h1)
  have h3 : (r:ℝ) ≤ T := NNReal.coe_le_coe.2 h2
  have h4 := (hsub (show (r:ℝ) ∈ Ioc r₀ (T:ℝ) from ⟨hrr, h3⟩))
  refine (gap_bound h h2 (M := 2*m) (fun s hs => ?_) hz).trans ?_
  · have h5 := (hsub (show s ∈ Ioc r₀ (T:ℝ) from ⟨hrr.trans_le hs.1, hs.2⟩)).1
    have h6 := h4.1
    rw [abs_lt] at h5 h6
    exact abs_le.2 ⟨by linarith [h5.1, h6.2], by linarith [h5.2, h6.1]⟩
  · have hsq : Real.sqrt ((T:ℝ) - r) ≤ m := Real.sqrt_le_iff.2 ⟨hm0.le, h4.2.le⟩
    linarith

theorem gap_comp (h : Reg w a) {r s T : ℝ≥0} (h0 : 0 < r) (hr : r ≤ s) (hs : s ≤ T) (hT : (T : ℝ≥0∞) ≤ a.life) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    gap a r T z = gap a r s (gap a s T z) := by
  have h1 := gap_mem h hs hz
  refine (zip_plate h h0 ((ENNReal.coe_le_coe.2 (hr.trans hs)).trans hT)).inj (gap_mem h (hr.trans hs) hz) (gap_mem h hr h1) ?_
  rw [← gap_zip h (hr.trans hs) hT hz, ← gap_zip h hr ((ENNReal.coe_le_coe.2 hs).trans hT) h1, ← gap_zip h hs hT hz]

theorem up_bar {z : ℂ} (hz : z ∈ QuantumZipper.H) : z ∈ Hbar := (show (0 : ℝ) < z.im from hz).le

/-- **The points over the tip at `T` go to the root.** -/
theorem gap_tip (h : Reg w a) (hl : a.life = ⊤) {T t₁ : ℝ≥0} (hT : 0 < T) (ht : T ≤ t₁) {p : ℂ} (hp : p ∈ Hbar) (he : zipMap a t₁ p = a.η T) :
    Tendsto (gap a T t₁) (𝓝[QuantumZipper.H] p) (𝓝 0) := by
  have hall : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life := fun t => by rw [hl]; exact le_top
  have hcl : closure QuantumZipper.H = Hbar := QuantumZipper.CA.Car.closure_H_eq_Hbar
  have hP := zip_plate h hT (hall T)
  have hP1 := zip_plate h (hT.trans_le ht) (hall t₁)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (T:ℝ)) (b := t₁)).exists_bound_of_continuousOn
    ((drv_cont h).sub (continuous_const (y := a.toDrive.realDriver T))).continuousOn
  set B := 24*C + 8*Real.sqrt ((t₁:ℝ) - T) with hB
  have hb : ∀ z ∈ QuantumZipper.H, ‖gap a T t₁ z - z‖ ≤ B := fun z hz => gap_bound h ht (fun s hs => hC s hs) hz
  rw [tendsto_iff_ultrafilter]
  intro l hl'
  have hlH : ∀ᶠ z in (l : Filter ℂ), z ∈ QuantumZipper.H := hl' self_mem_nhdsWithin
  have hlp : Tendsto id (l : Filter ℂ) (𝓝 p) := hl'.trans nhdsWithin_le_nhds
  have hbd : ∀ᶠ z in (l : Filter ℂ), gap a T t₁ z ∈ closedBall p (B + 1) ∩ Hbar := by
    filter_upwards [hlH, hlp.eventually (ball_mem_nhds p one_pos)] with z hz hz1
    refine ⟨?_, up_bar (gap_mem h ht hz)⟩
    rw [mem_closedBall, dist_eq_norm]
    have h3 : ‖z - p‖ < 1 := by rw [← dist_eq_norm]; exact hz1
    calc ‖gap a T t₁ z - p‖ = ‖(gap a T t₁ z - z) + (z - p)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [hb z hz])
  have hKc : IsCompact (closedBall p (B + 1) ∩ Hbar) :=
    (isCompact_closedBall _ _).inter_right (by rw [← hcl]; exact isClosed_closure)
  obtain ⟨q, hq, hql⟩ := hKc.ultrafilter_le_nhds (l.map (gap a T t₁)) (le_principal_iff.2 hbd)
  have hFq : Tendsto (gap a T t₁) (l : Filter ℂ) (𝓝 q) := hql
  have h1 : Tendsto (fun z => zipMap a T (gap a T t₁ z)) (l : Filter ℂ) (𝓝 (zipMap a T q)) :=
    (hP.cont q hq.2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hFq, hlH.mono fun z hz => up_bar (gap_mem h ht hz)⟩)
  have h2 : Tendsto (zipMap a t₁) (l : Filter ℂ) (𝓝 (zipMap a t₁ p)) :=
    (hP1.cont p hp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlp, hlH.mono fun z hz => up_bar hz⟩)
  rw [he] at h2
  have h3 := tendsto_nhds_unique h1 (h2.congr' (hlH.mono fun z hz => gap_zip h ht (hall t₁) hz))
  have h4 := N63_6Fin.tip_only h hl hT hq.2 h3
  rwa [h4] at hFq

/-- **One half-disk around `p` goes into a small half-disk around the root**, for all times shortly before `T`. -/
theorem gap_small (h : Reg w a) (hl : a.life = ⊤) {T t₁ : ℝ≥0} (hT : 0 < T) (ht : T ≤ t₁) {p : ℂ} (hp : p ∈ Hbar) (he : zipMap a t₁ p = a.η T)
    {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∃ t₂ : ℝ≥0, 0 < t₂ ∧ t₂ < T ∧ ∀ t, t₂ ≤ t → t ≤ T → ∀ z ∈ QuantumZipper.H, ‖z - p‖ < r → ‖gap a t t₁ z‖ < ε := by
  obtain ⟨t₂, h1, h2, h3⟩ := gap_near h hT (half_pos hε)
  have h4 := (gap_tip h hl hT ht hp he).eventually (ball_mem_nhds 0 (half_pos hε))
  obtain ⟨r, hr, h5⟩ := Metric.mem_nhdsWithin_iff.1 h4
  refine ⟨r, hr, t₂, h1, h2, fun t ht2 htT z hz hzp => ?_⟩
  have h6 : gap a T t₁ z ∈ ball (0:ℂ) (ε/2) := h5 ⟨by rw [mem_ball, dist_eq_norm]; exact hzp, hz⟩
  rw [mem_ball_zero_iff] at h6
  rw [gap_comp h (h1.trans_le ht2) htT ht (by rw [hl]; exact le_top) hz]
  have h7 := h3 t ht2 htT _ (gap_mem h ht hz)
  have h8 := norm_le_norm_add_norm_sub' (gap a t T (gap a T t₁ z)) (gap a T t₁ z)
  linarith

/-- **The inverse maps shortly before `T` send one half-disk around the root into the window.** -/
theorem zip_into (h : Reg w a) {T : ℝ≥0} (hT : 0 < T) (hl : (T : ℝ≥0∞) ≤ a.life) {V : Set ℂ} (hV : IsOpen V) (h0 : a.η T ∈ V)
    (hz0 : zipMap a T 0 = a.η T) (hK : fwdHull a.toDrive.realDriver T ⊆ V) :
    ∃ r > 0, ∃ t₂ : ℝ≥0, 0 < t₂ ∧ t₂ < T ∧ ∀ t, t₂ ≤ t → t ≤ T → ∀ z ∈ QuantumZipper.H, ‖z‖ < r → zipMap a t z ∈ V := by
  have hP := zip_plate h hT hl
  have h0' : (0:ℂ) ∈ Hbar := by show (0:ℝ) ≤ (0:ℂ).im; simp
  obtain ⟨r, hr, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((hP.cont 0 h0').preimage_mem_nhdsWithin (hV.mem_nhds (by rw [hz0]; exact h0)))
  obtain ⟨t₂, a1, a2, a3⟩ := gap_near h hT (show 0 < r/4 by positivity)
  refine ⟨r/2, by positivity, t₂, a1, a2, fun t ht2 htT z hz hzr => ?_⟩
  by_contra hn
  have hPt := zip_plate h (a1.trans_le ht2) ((ENNReal.coe_le_coe.2 htT).trans hl)
  have h2 : zipMap a t z ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver T := ⟨hPt.up hz, fun h3 => hn (hK h3)⟩
  have h3 : fwdMap a.toDrive.realDriver T (zipMap a t z) ∈ QuantumZipper.H := QuantumZipper.FwdHolo.mapsTo_fwdMap (drv_cont h) T.coe_nonneg h2
  have h4 : zipMap a T (fwdMap a.toDrive.realDriver T (zipMap a t z)) = zipMap a t z := by
    rw [zip_eq h hl h3]; exact QuantumZipper.RS.fwdMapInv_fwdMap (drv_cont h) (drv_zero h) T.coe_nonneg h2
  set u := fwdMap a.toDrive.realDriver T (zipMap a t z) with hu
  have h5 : z = gap a t T u := hPt.inj hz (gap_mem h htT h3) (by rw [← gap_zip h htT hl h3, h4])
  have h6 := a3 t ht2 htT u h3
  rw [← h5] at h6
  have h7 : ‖u‖ < r := by
    have := norm_le_norm_add_norm_sub' u z
    rw [norm_sub_rev] at this
    linarith
  have h8 : zipMap a T u ∈ V := h1 ⟨mem_ball_zero_iff.2 h7, up_bar h3⟩
  rw [h4] at h8
  exact hn h8

/-- The increment is the inverse map of the later stage. -/
theorem later_gap (hX : Reg w a) {T u : ℝ≥0} (R : Rst a (later a w T) T) (hb : Reg v (later a w T)) (hu : (u : ℝ≥0∞) ≤ (later a w T).life)
    {z : ℂ} (hz : z ∈ QuantumZipper.H) : zipMap (later a w T) u z = gap a T (T + u) z := by
  have h1 := (N59_1Fin.comp_aux hX R hb hu z hz).1
  have h2 : zipMap (later a w T) u z ∈ QuantumZipper.H := by
    rw [zip_eq hb hu hz]; exact QuantumZipper.RS.fwdMapInv_mem_H (drv_cont hb) (drv_zero hb) u.coe_nonneg hz
  refine (zip_plate hX R.pos R.lt.le).inj h2 (gap_mem hX le_self_add hz) ?_
  rw [← h1, ← gap_zip hX le_self_add (N59_1Fin.le_of_later R hu) hz]

end IGBlueprint.Lib.N65_1Fin
