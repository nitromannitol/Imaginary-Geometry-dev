import IGBlueprint.Lib.N11_1FinStpRun
import IGBlueprint.Lib.N11_1FinStpHit

/-! # Node 11.1, `Landing`: the force points when the tip reaches a new real point

The time `T` may be the lifetime. The tip is at `p`, beyond the earlier real points on its side.
* `Swal`: the point `p` is swallowed at `T` and the points beyond `p` are alive.
* `right_iff`, `left_iff`: the force points which are at the tip at time `T` are those up to `p` on the side of `p`.
* `sum_right`, `sum_left`: their weights add up to more than `-2` before the lifetime and to at most `-2` at it. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.MartChar.RealFlow
open QuantumZipper (H Hbar fwdHull fwdMap IsForwardSol)
open IGBlueprint.Lib.N4_1Chain

namespace IGBlueprint.Lib.N11_1FinStpLan

open IGBlueprint.Lib.N11_1FinStpDefs IGBlueprint.Lib.N11_1FinStpHull IGBlueprint.Lib.N11_1FinStpBase

/-- The positive point `p` is swallowed at `T` and the points beyond `p` are alive. -/
structure Swal (W : ℝ → ℝ) (T p : ℝ) : Prop where
  cont : Continuous W
  zero : W 0 = 0
  pos : 0 < p
  sw : RealSwallowAt W p T
  far : ∀ z : ℝ, p < z → ∃ u, IsForwardSol W (z : ℂ) T u

namespace Swal

variable {W : ℝ → ℝ} {T p : ℝ} (h : Swal W T p)
include h

theorem img {z s : ℝ} (hz : 0 < z) (hs : 0 ≤ s) (hA : ∃ u, IsForwardSol W (z : ℂ) s u) :
    rightImg W z s = (fwdMap W s z).re + W s := by
  have hA' : Alive W z s := (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive h.cont (by rwa [h.zero])).1 hA
  rw [rightImg_eq_gImg h.cont hs hA',
    InteractingSLE.fwdMap_eq_of_isForwardSol h.cont (WangWu.isForwardSol_of_alive h.cont hA') ⟨hs, le_rfl⟩,
    gImg, ofReal_re, add_comm]

theorem lim : Tendsto (fun s => (fwdMap W s p).re + W s) (𝓝[<] T) (𝓝 (W T)) := by
  have h1 := tendsto_fwdMap_of_realSwallowAt h.cont h.zero h.pos h.sw
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  have h3 := h2.add ((h.cont.tendsto T).mono_left nhdsWithin_le_nhds)
  simpa using h3

theorem ev : ∀ᶠ s in 𝓝[<] T, 0 < s ∧ s < T := by
  filter_upwards [Ioo_mem_nhdsLT h.sw.1] with s hs using hs

theorem le_tip : p ≤ W T := by
  refine ge_of_tendsto h.lim ?_
  filter_upwards [h.ev] with s hs
  obtain ⟨v, hv⟩ := h.sw.2.1 s ⟨hs.1.le, hs.2⟩
  have h1 := re_add_monotoneOn h.cont h.zero h.pos hs.1.le hv ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1.le
  have h2 := (hv.2 0 ⟨le_rfl, hs.1.le⟩).2
  simp only [h.zero, ofReal_zero, sub_zero, intervalIntegral.integral_same, add_zero] at h2 h1
  rw [h2, ofReal_re] at h1
  rwa [InteractingSLE.fwdMap_eq_of_isForwardSol h.cont hv ⟨hs.1.le, le_rfl⟩]

theorem low {z v : ℝ} (hz : z ≤ p) (hv : Tendsto (fun s => rightImg W z s) (𝓝[<] T) (𝓝 v)) : v ≤ W T := by
  refine le_of_tendsto_of_tendsto hv h.lim ?_
  filter_upwards [h.ev] with s hs
  have hA := h.sw.2.1 s ⟨hs.1.le, hs.2⟩
  have hA' : Alive W p s :=
    (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive h.cont (by rw [h.zero]; exact h.pos)).1 hA
  rw [← h.img h.pos hs.1.le hA]
  rcases hz.lt_or_eq with hz | rfl
  · rw [rightImg_eq_gImg h.cont hs.1.le hA']
    exact rightImg_le_gImg h.cont hs.1.le hz hA'
  · exact le_rfl

theorem high {z v : ℝ} (hz : p < z) (hv : Tendsto (fun s => rightImg W z s) (𝓝[<] T) (𝓝 v)) : W T < v := by
  have hz0 := h.pos.trans hz
  obtain ⟨u, hu⟩ := h.far z hz
  have hT := h.sw.1
  have h1 : Tendsto (fun s => (u s).re + W s) (𝓝[<] T) (𝓝 ((u T).re + W T)) := by
    refine Tendsto.add ?_ ((h.cont.tendsto T).mono_left nhdsWithin_le_nhds)
    have h2 : ContinuousWithinAt u (Iio T) T :=
      (hu.1 T ⟨hT.le, le_rfl⟩).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsLT hT) Ioo_subset_Icc_self)
    exact (Complex.continuous_re.tendsto _).comp h2
  have h3 : v = (u T).re + W T := by
    refine tendsto_nhds_unique (hv.congr' ?_) h1
    filter_upwards [h.ev] with s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    rw [h.img hz0 hs.1.le ⟨u, isForwardSol_mono hu hs.2.le⟩, InteractingSLE.fwdMap_eq_of_isForwardSol h.cont hu hs']
  have h4 := re_fwdMap_pos h.cont h.zero hz0 hu (t := T) ⟨hT.le, le_rfl⟩
  rw [InteractingSLE.fwdMap_eq_of_isForwardSol h.cont hu ⟨hT.le, le_rfl⟩] at h4
  linarith

end Swal

/-! ### The tip at a real point -/

theorem fillH_congr {A B : Set ℂ} (h : ∀ z ∈ QuantumZipper.H, z ∈ closure A ↔ z ∈ closure B) :
    fillH A = fillH B := by
  have h1 : QuantumZipper.H \ closure A = QuantumZipper.H \ closure B := by
    ext z
    exact and_congr_right fun hz => not_congr (h z hz)
  unfold fillH
  rw [h1]
  ext z
  exact and_congr_right fun hz => or_congr_left (h z hz)

variable {k : ℝ} {w : Word} {a : Stage} {T : ℝ≥0} {p : ℝ}

theorem contD (h : Nice k w a) : Continuous a.toDrive.realDriver := h.contW.comp continuous_real_toNNReal

theorem zeroD (h : Nice k w a) : a.toDrive.realDriver 0 = 0 := by
  show a.W (0 : ℝ).toNNReal = 0
  rw [Real.toNNReal_zero]; exact h.gen.1.2.1

theorem hull_eq (h : Nice k w a) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) :
    fwdHull a.toDrive.realDriver t = fillH (a.track t) :=
  trace_hull h.contW h.gen.1.2.1 h.cont h.generated ht le_rfl (Or.inr ht0)

theorem comp_track (h : Nice k w a) (t : ℝ≥0) : IsCompact (a.track t) := isCompact_Icc.image h.cont

/-- A real point at the tip is swallowed. -/
theorem dead (h : Nice k w a) (hT : 0 < T) (hl : (T : ℝ≥0∞) ≤ a.life) (hp : a.η T = p) :
    ¬ ∃ u, IsForwardSol a.toDrive.realDriver (p : ℂ) T u := by
  rintro ⟨u, hu⟩
  have h1 := ZhanGT4.A2TipSep.not_mem_closure_fwdHull_of_isForwardSol (contD h) T.coe_nonneg hu
  obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ h1
  have h2 : ∀ᶠ v in 𝓝 T, a.η v ∈ ball (p : ℂ) δ := by
    have := h.cont.tendsto T
    rw [hp] at this
    exact this (ball_mem_nhds _ hδ)
  obtain ⟨l, hlT, hl'⟩ := exists_Ioc_subset_of_mem_nhds h2 ⟨0, hT⟩
  obtain ⟨v, hv, hvT⟩ := exists_between hlT
  have hv0 : 0 < v := lt_of_le_of_lt zero_le hv
  have hvl : (v : ℝ≥0∞) ≤ a.life := (ENNReal.coe_le_coe.2 hvT.le).trans hl
  have e : fwdHull a.toDrive.realDriver v = fwdHull a.toDrive.realDriver T := by
    rw [hull_eq h hv0 hvl, hull_eq h hT hl]
    refine fillH_congr fun z hz => ?_
    rw [(comp_track h v).isClosed.closure_eq, (comp_track h T).isClosed.closure_eq]
    refine ⟨fun hh => image_mono (Icc_subset_Icc_right hvT.le) hh, ?_⟩
    rintro ⟨s, hs, rfl⟩
    by_contra hn
    have hs' : v < s := not_le.1 fun hh => hn ⟨s, ⟨zero_le, hh⟩, rfl⟩
    have h3 : a.η s ∈ ball (p : ℂ) δ := hl' ⟨hv.trans hs', hs.2⟩
    refine hd h3 (subset_closure ?_)
    rw [hull_eq h hT hl]
    exact mem_fillH_of_mem_closure hz (subset_closure ⟨s, hs, rfl⟩)
  have c1 := hcap_fwdHull (contD h) (zeroD h) v.coe_nonneg
  have c2 := hcap_fwdHull (contD h) (zeroD h) T.coe_nonneg
  have c3 := HPHull.hcap_congr (A := ⟨_, isHPHull_fwdHull (contD h) v.coe_nonneg⟩)
    (B := ⟨_, isHPHull_fwdHull (contD h) T.coe_nonneg⟩) e
  rw [c1, c2] at c3
  have : (v : ℝ) < T := by exact_mod_cast hvT
  linarith

theorem alive_of (h : Nice k w a) {t : ℝ≥0} (h0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) {z : ℝ} (hz : z ≠ 0)
    (hz' : ∃ r > 0, Disjoint (ball (z : ℂ) r) (fillH (a.track t))) :
    ∃ u, IsForwardSol a.toDrive.realDriver (z : ℂ) t u :=
  alive (contD h) (zeroD h) t.coe_nonneg (by rw [hull_eq h h0 ht]; exact hz') hz

/-- The times before `T` from positive times. -/
theorem sw_of (h : Nice k w a) (hT : 0 < T) (hl : (T : ℝ≥0∞) ≤ a.life) (hp : a.η T = p)
    (hA : ∀ t : ℝ≥0, 0 < t → t < T → ∃ u, IsForwardSol a.toDrive.realDriver (p : ℂ) t u) :
    RealSwallowAt a.toDrive.realDriver p T := by
  refine ⟨NNReal.coe_pos.2 hT, fun s hs => ?_, dead h hT hl hp⟩
  obtain ⟨t, ht, htT⟩ := exists_between (max_lt hT ((Real.toNNReal_lt_iff_lt_coe hs.1).2 hs.2))
  obtain ⟨u, hu⟩ := hA t (lt_of_le_of_lt (le_max_left _ _) ht) htT
  exact ⟨u, isForwardSol_mono hu ((Real.le_coe_toNNReal s).trans
    (by exact_mod_cast ((le_max_right _ _).trans_lt ht).le))⟩

theorem swal_right (h : Nice k w a) (hT : 0 < T) (hl : (T : ℝ≥0∞) ≤ a.life) (hp : a.η T = p) (h0 : 0 < p)
    (hb : ∀ v < T, ∀ q : ℝ, a.η v = q → q < p) : Swal a.toDrive.realDriver T p := by
  refine ⟨contD h, zeroD h, h0, sw_of h hT hl hp fun t ht htT => ?_, fun z hz => ?_⟩
  · refine alive_of h ht ((ENNReal.coe_le_coe.2 htT.le).trans hl) h0.ne' ?_
    refine InteractingSLE.Theorem14.SB.Lx.exists_ball_disjoint_fillH_right (comp_track h t) ?_
    rintro y ⟨v, hv, hvy⟩
    exact hb v (hv.2.trans_lt htT) y hvy
  · refine alive_of h hT hl (h0.trans hz).ne' ?_
    refine InteractingSLE.Theorem14.SB.Lx.exists_ball_disjoint_fillH_right (comp_track h T) ?_
    rintro y ⟨v, hv, hvy⟩
    rcases hv.2.lt_or_eq with hv' | rfl
    · exact (hb v hv' y hvy).trans hz
    · rwa [ofReal_injective (hvy.symm.trans hp)]

theorem swal_left (h : Nice k w a) (hT : 0 < T) (hl : (T : ℝ≥0∞) ≤ a.life) (hp : a.η T = p) (h0 : p < 0)
    (hb : ∀ v < T, ∀ q : ℝ, a.η v = q → p < q) : Swal (-a.toDrive.realDriver) T (-p) := by
  refine ⟨(contD h).neg, by simp [zeroD h], neg_pos.2 h0, IGBlueprint.Lib.N2_8.realSwallowAt_neg
    (sw_of h hT hl hp fun t ht htT => ?_), fun z hz => ?_⟩
  · refine alive_of h ht ((ENNReal.coe_le_coe.2 htT.le).trans hl) h0.ne ?_
    refine InteractingSLE.Theorem14.SB.Lw.exists_ball_disjoint_fillH (comp_track h t) ?_
    rintro y ⟨v, hv, hvy⟩
    exact hb v (hv.2.trans_lt htT) y hvy
  · have hz' : -z < p := by linarith
    obtain ⟨u, hu⟩ := alive_of h hT hl (hz'.trans h0).ne (by
      refine InteractingSLE.Theorem14.SB.Lw.exists_ball_disjoint_fillH (comp_track h T) ?_
      rintro y ⟨v, hv, hvy⟩
      rcases hv.2.lt_or_eq with hv' | rfl
      · exact hz'.trans (hb v hv' y hvy)
      · rwa [ofReal_injective (hvy.symm.trans hp)])
    have h1 := LP.isForwardSol_neg hu
    rw [IGBlueprint.Lib.N2_8.reflectC_ofReal, neg_neg] at h1
    exact ⟨_, h1⟩

/-! ### The force points at the time `T` -/

theorem lim_nn {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    Tendsto (fun s : ℝ => f s.toNNReal) (𝓝[<] (T : ℝ)) (𝓝 (f T)) := by
  have h1 := ((hf.comp continuous_real_toNNReal).tendsto (T : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio (T : ℝ)))
  simpa only [Function.comp_def, Real.toNNReal_coe] using h1

theorem ev_lt (hT : 0 < T) (hl : (T : ℝ≥0∞) ≤ a.life) :
    ∀ᶠ s : ℝ in 𝓝[<] (T : ℝ), 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < a.life := by
  filter_upwards [Ioo_mem_nhdsLT (NNReal.coe_pos.2 hT)] with s hs
  exact ⟨hs.1.le, (ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe hs.1.le).2 hs.2)).trans_le hl⟩

theorem life_pos (hT : 0 < T) (hl : (T : ℝ≥0∞) ≤ a.life) : ((0 : ℝ≥0) : ℝ≥0∞) < a.life :=
  (ENNReal.coe_lt_coe.2 hT).trans_le hl

theorem lim_right (h : Nice k w a) (hT : 0 < T) (hl : (T : ℝ≥0∞) ≤ a.life) (j : Fin w.right.length) :
    Tendsto (fun s : ℝ => rightImg a.toDrive.realDriver (w.xR j) s) (𝓝[<] (T : ℝ)) (𝓝 (a.toDrive.right w j T)) := by
  obtain ⟨B, hB⟩ := h.path
  refine (lim_nn (h.fr.2.1 .right j.val) T).congr' ?_
  filter_upwards [ev_lt hT hl] with s hs
  have := (N4_6ForwardMarks.force_images_actual h.contW hB hs.2).1 j
  rwa [Real.coe_toNNReal s hs.1] at this

theorem lim_left (h : Nice k w a) (hT : 0 < T) (hl : (T : ℝ≥0∞) ≤ a.life) (i : Fin w.left.length) :
    Tendsto (fun s : ℝ => rightImg (-a.toDrive.realDriver) (-w.xL i) s) (𝓝[<] (T : ℝ))
      (𝓝 (-a.toDrive.left w i T)) := by
  obtain ⟨B, hB⟩ := h.path
  refine (lim_nn (h.fr.2.1 .left i.val).neg T).congr' ?_
  filter_upwards [ev_lt hT hl] with s hs
  have := (N4_6ForwardMarks.force_images_actual h.contW hB hs.2).2 i
  rw [Real.coe_toNNReal s hs.1] at this
  show -a.toDrive.left w i s.toNNReal = _
  rw [this, neg_neg]

/-- The marks and the tip up to the lifetime. -/
theorem order (h : Nice k w a) (hT : 0 < T) (hl : (T : ℝ≥0∞) ≤ a.life) :
    (∀ i, a.toDrive.left w i T ≤ a.W T) ∧ (∀ j, a.W T ≤ a.toDrive.right w j T) ∧
      (∀ i, a.toDrive.left w i T ≤ w.xL i ∧ w.xL i ≤ 0) ∧ ∀ j, w.xR j ≤ a.toDrive.right w j T ∧ 0 ≤ w.xR j := by
  obtain ⟨B, hB⟩ := h.path
  obtain ⟨w0, l0, r0, -, -, -, -, hLw, hwR, -, -, -, -, hL, hR, -, -, -, -, -⟩ := hB
  have h0 := life_pos hT hl
  have hlt : ∀ {t : ℝ≥0}, (t : ℝ≥0∞) < a.life → ∀ s ∈ Icc (0 : ℝ) t, (s.toNNReal : ℝ≥0∞) < a.life := fun ht s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) ht
  refine ⟨fun i => ?_, fun j => ?_, fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
  · refine le_of_tendsto_of_tendsto (lim_nn (h.fr.2.1 .left i.val) T) (lim_nn h.contW T) ?_
    filter_upwards [ev_lt hT hl] with s hs using hLw _ hs.2 i
  · refine le_of_tendsto_of_tendsto (lim_nn h.contW T) (lim_nn (h.fr.2.1 .right j.val) T) ?_
    filter_upwards [ev_lt hT hl] with s hs using hwR _ hs.2 j
  · refine le_of_tendsto (lim_nn (h.fr.2.1 .left i.val) T) ?_
    filter_upwards [ev_lt hT hl] with s hs
    have h1 := hL _ hs.2 i
    have h2 : 0 ≤ ∫ r in (0 : ℝ)..s.toNNReal, -(2 / (a.toDrive.left w i r.toNNReal - a.W r.toNNReal)) := by
      refine intervalIntegral.integral_nonneg s.toNNReal.coe_nonneg fun r hr => neg_nonneg.2 ?_
      exact div_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.2 (hLw _ (hlt hs.2 r hr) i))
    rw [intervalIntegral.integral_neg] at h2
    exact h1.trans_le (add_le_of_nonpos_right (neg_nonneg.1 h2))
  · have := hLw 0 h0 i
    rwa [l0, w0] at this
  · refine ge_of_tendsto (lim_nn (h.fr.2.1 .right j.val) T) ?_
    filter_upwards [ev_lt hT hl] with s hs
    have h1 := hR _ hs.2 j
    have h2 : 0 ≤ ∫ r in (0 : ℝ)..s.toNNReal, 2 / (a.toDrive.right w j r.toNNReal - a.W r.toNNReal) := by
      refine intervalIntegral.integral_nonneg s.toNNReal.coe_nonneg fun r hr => ?_
      exact div_nonneg zero_le_two (sub_nonneg.2 (hwR _ (hlt hs.2 r hr) j))
    exact (le_add_of_nonneg_right h2).trans_eq h1.symm
  · have := hwR 0 h0 j
    rwa [r0, w0] at this

theorem right_iff (h : Nice k w a) (hT : 0 < T) (hl : (T : ℝ≥0∞) ≤ a.life) (S : Swal a.toDrive.realDriver T p) :
    (∀ i, a.toDrive.left w i T ≠ a.W T) ∧ ∀ j, a.toDrive.right w j T = a.W T ↔ w.xR j ≤ p := by
  obtain ⟨-, h2, h3, -⟩ := order h hT hl
  refine ⟨fun i => ?_, fun j => ⟨fun e => ?_, fun hj => ?_⟩⟩
  · have h4 := S.le_tip
    rw [driver_T] at h4
    exact (((h3 i).1.trans (h3 i).2).trans_lt (S.pos.trans_le h4)).ne
  · by_contra hj
    have h4 := S.high (not_le.1 hj) (lim_right h hT hl j)
    rw [driver_T, e] at h4
    exact lt_irrefl _ h4
  · have h4 := S.low hj (lim_right h hT hl j)
    rw [driver_T] at h4
    exact le_antisymm h4 (h2 j)

theorem left_iff (h : Nice k w a) (hT : 0 < T) (hl : (T : ℝ≥0∞) ≤ a.life)
    (S : Swal (-a.toDrive.realDriver) T (-p)) :
    (∀ j, a.toDrive.right w j T ≠ a.W T) ∧ ∀ i, a.toDrive.left w i T = a.W T ↔ p ≤ w.xL i := by
  obtain ⟨h1, -, -, h3⟩ := order h hT hl
  have hd : (-a.toDrive.realDriver) (T : ℝ) = -a.W T := congrArg Neg.neg (driver_T a T)
  refine ⟨fun j => ?_, fun i => ⟨fun e => ?_, fun hi => ?_⟩⟩
  · have h4 := S.le_tip
    have h5 := S.pos
    rw [hd] at h4
    have := h3 j
    exact (show a.W T < a.toDrive.right w j T by linarith).ne'
  · by_contra hi
    have h4 := S.high (neg_lt_neg (not_le.1 hi)) (lim_left h hT hl i)
    rw [hd, e] at h4
    exact lt_irrefl _ h4
  · have h4 := S.low (neg_le_neg hi) (lim_left h hT hl i)
    rw [hd] at h4
    exact le_antisymm (h1 i) (by linarith)

/-! ### The sums of the weights -/

theorem thr_lt (h : Nice k w a) (hl : (T : ℝ≥0∞) < a.life) : ¬ ForceWord.ThresholdCondition w.ρL w.ρR (a.W T)
    (fun i => a.toDrive.left w i T) (fun j => a.toDrive.right w j T) := by
  obtain ⟨B, hB⟩ := h.path
  exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T hl

theorem thr_eq (h : Nice k w a) (hT : 0 < T) (hl : (T : ℝ≥0∞) = a.life) : ForceWord.ThresholdCondition w.ρL w.ρR
    (a.W T) (fun i => a.toDrive.left w i T) (fun j => a.toDrive.right w j T) := by
  obtain ⟨B, hB⟩ := h.path
  refine hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T hT hl _ _ _ ?_
  have h1 : Continuous fun t => (a.W t, (fun i => a.toDrive.left w i t), fun i => a.toDrive.right w i t) :=
    h.contW.prodMk ((continuous_pi fun (i : Fin w.left.length) => h.fr.2.1 .left i.val).prodMk
      (continuous_pi fun (i : Fin w.right.length) => h.fr.2.1 .right i.val))
  exact (h1.tendsto _).mono_left nhdsWithin_le_nhds

/-- The weights up to a real point `p > 0` which the curve reaches at `T`. -/
theorem sum_right (h : Nice k w a) (hT : 0 < T) (hl : (T : ℝ≥0∞) ≤ a.life) (hp : a.η T = p) (h0 : 0 < p)
    (hb : ∀ v < T, ∀ q : ℝ, a.η v = q → q < p) :
    (T : ℝ≥0∞) < a.life ↔ -2 < ∑ j ∈ Finset.univ.filter (fun j => w.xR j ≤ p), w.ρR j := by
  obtain ⟨h1, h2⟩ := right_iff h hT hl (swal_right h hT hl hp h0 hb)
  have e1 : (Finset.univ.filter fun i => a.toDrive.left w i T = a.W T) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun i _ => h1 i
  have e2 : (Finset.univ.filter fun j => a.toDrive.right w j T = a.W T) =
      Finset.univ.filter fun j => w.xR j ≤ p := Finset.filter_congr fun j _ => h2 j
  constructor
  · intro hlt
    have := thr_lt h hlt
    simp only [ForceWord.ThresholdCondition, e2, not_or, not_le] at this
    exact this.2
  · intro hs
    by_contra hlt
    have := thr_eq h hT (le_antisymm hl (not_lt.1 hlt))
    simp only [ForceWord.ThresholdCondition, e1, e2, Finset.sum_empty] at this
    rcases this with h3 | h3 <;> linarith

theorem sum_left (h : Nice k w a) (hT : 0 < T) (hl : (T : ℝ≥0∞) ≤ a.life) (hp : a.η T = p) (h0 : p < 0)
    (hb : ∀ v < T, ∀ q : ℝ, a.η v = q → p < q) :
    (T : ℝ≥0∞) < a.life ↔ -2 < ∑ i ∈ Finset.univ.filter (fun i => p ≤ w.xL i), w.ρL i := by
  obtain ⟨h1, h2⟩ := left_iff h hT hl (swal_left h hT hl hp h0 hb)
  have e1 : (Finset.univ.filter fun i => a.toDrive.right w i T = a.W T) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun i _ => h1 i
  have e2 : (Finset.univ.filter fun j => a.toDrive.left w j T = a.W T) =
      Finset.univ.filter fun j => p ≤ w.xL j := Finset.filter_congr fun j _ => h2 j
  constructor
  · intro hlt
    have := thr_lt h hlt
    simp only [ForceWord.ThresholdCondition, e2, not_or, not_le] at this
    exact this.1
  · intro hs
    by_contra hlt
    have := thr_eq h hT (le_antisymm hl (not_lt.1 hlt))
    simp only [ForceWord.ThresholdCondition, e1, e2, Finset.sum_empty] at this
    rcases this with h3 | h3 <;> linarith

end IGBlueprint.Lib.N11_1FinStpLan
