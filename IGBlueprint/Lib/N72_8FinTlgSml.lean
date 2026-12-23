import IGBlueprint.Lib.N27_4FinNear

/-!
# Node 72.8, `Tsn.LocalGo`: landings near a contact

`small_local`: `N27_4Fin.landing_small` for a strand with a finite life, which may visit the other side at other times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_8Fin.Tlg

open IGBlueprint InteractingSLE IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N27_4Fin
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)

variable {e : Side} {a b : Stage} {w : Word}

theorem later_inj (h : Reg w a) {r : ℝ≥0} (hr : 0 < r) (hrl : (r : ℝ≥0∞) < a.life) (hb : Later a r b) :
    InjOn b.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ b.life} := by
  have hle : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ b.life → ((r + s : ℝ≥0) : ℝ≥0∞) ≤ a.life := fun s hs => by
    rw [hb.life] at hs
    rw [ENNReal.coe_add]
    exact (add_le_add_right hs _).trans (add_tsub_cancel_of_le hrl.le).le
  intro s hs s' hs' he
  have h1 := hb.tip h hr hrl s
  rw [he, hb.tip h hr hrl s'] at h1
  exact (add_left_cancel (h.inj (hle _ hs') (hle _ hs) h1)).symm

theorem later_miss (h : Reg w a) {r : ℝ≥0} (hr : 0 < r) (hrl : (r : ℝ≥0∞) < a.life) (hb : Later a r b) (hn : NewRecord a e.opp r) (s : ℝ≥0)
    (hs : (s : ℝ≥0∞) ≤ b.life) (he : ∀ x ∈ e.ray, a.η (r + s) ≠ (x : ℂ)) {x : ℝ} (hx : x ∈ e.ray) : b.η s ≠ (x : ℂ) := by
  intro h1
  have h2 := hb.tip h hr hrl s
  obtain ⟨t, ht, rfl, -⟩ := mem_ray hx
  rw [h1] at h2
  have hle : ((r + s : ℝ≥0) : ℝ≥0∞) ≤ a.life := by
    rw [hb.life] at hs
    rw [ENNReal.coe_add]
    exact (add_le_add_right hs _).trans (add_tsub_cancel_of_le hrl.le).le
  rcases (landing_map h hr hrl.le hn).base t ht with ⟨τ, hτ, h3⟩ | ⟨y, hy, h3⟩
  · have h4 := h.inj ((ENNReal.coe_le_coe.2 hτ.2).trans hrl.le) hle (h3.trans h2)
    have h5 : s = 0 := by
      have h6 : r + s ≤ r := h4 ▸ hτ.2
      exact le_antisymm (by simpa using h6) bot_le
    rw [h5, hb.gen.1.1] at h1
    have h6 := Complex.ofReal_eq_zero.1 h1.symm
    rcases mul_eq_zero.1 h6 with h7 | h7
    · exact side_ne e h7
    · exact ht.ne' h7
  · exact he _ (ray_of hy) (h2.symm.trans h3)

theorem unzip_shift' (h : Reg w a) {r u : ℝ≥0} (hb : Later a r b) (hu : (u : ℝ≥0∞) < b.life) {z : ℂ}
    (hz : z ∈ QuantumZipper.H) : a.unzip (r + u) z = a.unzip r (b.unzip u z) := by
  show fwdMapInv a.toDrive.realDriver ((r + u : ℝ≥0) : ℝ) z = _
  rw [NNReal.coe_add, QuantumZipper.RS.fwdMapInv_add_shift (drv_cont h) (drv_zero h) r.coe_nonneg
    u.coe_nonneg hz]
  congr 1
  refine (Sec7.fwdMapInv_eqOn_of_eqOn (hb.drv.comp continuous_real_toNNReal) ?_ ?_ ?_ u.coe_nonneg
    (fun s hs => ?_) hz).symm
  · show b.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]; exact hb.zero
  · exact QuantumZipper.RS.continuous_shiftDrive (drv_cont h) r
  · exact QuantumZipper.RS.shiftDrive_zero _ _
  · show b.W s.toNNReal = a.W ((r : ℝ) + s).toNNReal - a.W (r : ℝ).toNNReal
    rw [hb.shift _ ((ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans_lt hu), Real.toNNReal_add r.coe_nonneg hs.1,
      Real.toNNReal_coe]

theorem trace_small' (hb : b.generated) (hW : Continuous b.W) (h0 : b.W 0 = 0)
    {u : ℝ≥0} (hu : (u : ℝ≥0∞) < b.life) {M : ℝ} (hM : ∀ s ≤ u, |b.W s| ≤ M) {s : ℝ≥0} (hs : s ≤ u) :
    ‖b.η s‖ ≤ M + 3 * Real.sqrt u := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 bot_le)
  have hs' : (s : ℝ) ≤ u := hs
  rcases eq_or_lt_of_le (bot_le : 0 ≤ s) with h1 | h1
  · subst h1
    rw [show b.η ⊥ = 0 from hb.1.1, norm_zero]; positivity
  have h2 : Tendsto (fwdMapInv b.toDrive.realDriver s) (𝓝[QuantumZipper.H] 0) (𝓝 (b.η s)) :=
    hb.1.tendsto_fwdMapInv_tip hW.continuousOn h0 ((ENNReal.coe_le_coe.2 hs).trans_lt hu)
  have h3 := YuanCorollary13.mem_closure_fwdHull_of_tendsto (hW.comp continuous_real_toNNReal)
    (by show b.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero]; exact h0) (show (0 : ℝ) < s from h1) h2
  have h4 := QuantumZipper.CaraR.fwdHull_subset_closedBall (A := b.toDrive.realDriver)
    (hW.comp continuous_real_toNNReal) (show (0 : ℝ) < s from h1) (M := M) fun r hr =>
      hM _ (by rw [Real.toNNReal_le_iff_le_coe]; exact hr.2.trans hs')
  have h5 := closure_minimal h4 isClosed_closedBall h3
  rw [mem_closedBall_zero_iff] at h5
  linarith [Real.sqrt_le_sqrt hs']

/-- **Landings near a visit.** -/
theorem small_local (h : Reg w a) {T r₁ : ℝ≥0} (hr₁ : r₁ < T) (hTl : (T : ℝ≥0∞) < a.life) (hn : NewRecord a e.opp T)
    (he : ∀ t ∈ Icc r₁ T, ∀ x ∈ e.ray, a.η t ≠ (x : ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ c > 0, ∃ r₀ < T, r₁ ≤ r₀ ∧ ∀ r, r₀ < r → r ≤ T → NewRecord a e.opp r →
      (∀ t > 0, ∃ y ≥ |(a.η r).re|, zipMap a r ((-(e.sign * t) : ℝ) : ℂ) = ((-(e.sign * y) : ℝ) : ℂ)) →
      ∀ b, Later a r b →
      (∀ z ∈ Hbar, ‖z‖ ≤ ρ → ‖zipMap a r z - a.η T‖ ≤ ε) ∧ ∀ s, r + s ≤ T → ‖b.η s‖ < c := by
  have hT : 0 < T := bot_le.trans_lt hr₁
  have hallt : ∀ t ≤ T, (t : ℝ≥0∞) < a.life := fun t ht => (ENNReal.coe_le_coe.2 ht).trans_lt hTl
  have hall : ∀ t ≤ T, (t : ℝ≥0∞) ≤ a.life := fun t ht => (hallt t ht).le
  have hLT := landing_map h hT hTl.le hn
  have h0b : (0 : ℂ) ∈ Hbar := by simpa using real_mem_Hbar 0
  obtain ⟨ρ₁, hρ₁, hFT⟩ : ∃ ρ₁ > 0, ∀ z ∈ Hbar, ‖z‖ < ρ₁ → ‖zipMap a T z - a.η T‖ < ε := by
    obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hLT.plate.cont 0 h0b) ε hε
    refine ⟨ρ₁, hρ₁, fun z hz hzn => ?_⟩
    have h2 := h1 hz (by rwa [dist_zero_right])
    rwa [dist_eq_norm, hLT.zero] at h2
  refine ⟨ρ₁ / 2, by positivity, fun c hc => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = min (ρ₁ / 8) c / 100 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hm1 : 100 * m ≤ ρ₁ / 8 := by rw [hm]; linarith [min_le_left (ρ₁ / 8) c]
  have hm2 : 100 * m ≤ c := by rw [hm]; linarith [min_le_right (ρ₁ / 8) c]
  have hev : ∀ᶠ r : ℝ≥0 in 𝓝 T, |a.W r - a.W T| < m / 2 ∧ (T : ℝ) - r < m ^ 2 ∧ ‖a.η r - a.η T‖ < ε := by
    refine ((h.fr.1.tendsto T).eventually (Metric.ball_mem_nhds _ (half_pos hm0))).and
      (Eventually.and ?_ ?_)
    · have h1 : Tendsto (fun r : ℝ≥0 => (T : ℝ) - r) (𝓝 T) (𝓝 ((T : ℝ) - T)) :=
        (continuous_const.sub NNReal.continuous_coe).tendsto T
      rw [sub_self] at h1
      exact h1.eventually (gt_mem_nhds (by positivity))
    · filter_upwards [(h.cont.tendsto T).eventually (Metric.ball_mem_nhds _ hε)] with r hr
      exact (dist_eq_norm (a.η r) (a.η T)) ▸ hr
  obtain ⟨r₀, hr₀, hsub⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨r₁, hr₁⟩
  refine ⟨max r₀ r₁, max_lt hr₀ hr₁, le_max_right _ _, fun r hr1' hr2 hrn hbk b hb => ?_⟩
  have hr1 : r₀ < r := (le_max_left _ _).trans_lt hr1'
  have hr1b : r₁ ≤ r := ((le_max_right _ _).trans_lt hr1').le
  have hr0 : 0 < r := lt_of_le_of_lt bot_le hr1
  obtain ⟨u, rfl⟩ : ∃ u, T = r + u := ⟨T - r, (add_tsub_cancel_of_le hr2).symm⟩
  have hbi : InjOn b.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ b.life} := later_inj h hr0 (hallt r hr2) hb
  have hballt : ∀ t ≤ u, (t : ℝ≥0∞) < b.life := fun t ht => by
    rw [hb.life]; refine lt_tsub_iff_right.2 ?_
    rw [add_comm, ← ENNReal.coe_add]; exact hallt _ (add_le_add_right ht r)
  have hM : ∀ s ≤ u, |b.W s| ≤ m := by
    intro s hs
    rw [hb.shift s (hballt s hs)]
    have h1 := (hsub ⟨hr1.trans_le (le_add_of_nonneg_right bot_le), add_le_add_right hs r⟩).1
    have h2 := (hsub ⟨hr1, hr2⟩).1
    have h3 : a.W (r + s) - a.W r = (a.W (r + s) - a.W (r + u)) - (a.W r - a.W (r + u)) := by ring
    rw [h3]
    linarith [abs_sub (a.W (r + s) - a.W (r + u)) (a.W r - a.W (r + u))]
  have hu : Real.sqrt u ≤ m := by
    have h1 := (hsub ⟨hr1, hr2⟩).2.1
    rw [NNReal.coe_add, add_sub_cancel_left] at h1
    exact Real.sqrt_le_iff.2 ⟨hm0.le, h1.le⟩
  refine ⟨?_, fun s hs => ?_⟩
  swap
  · have h1 := trace_small' hb.gen hb.drv hb.zero (hballt u le_rfl) hM (le_of_add_le_add_left hs)
    linarith
  rcases eq_or_lt_of_le (bot_le : 0 ≤ u) with hu0 | hu0
  · subst hu0
    intro z hz hzn
    have h1 := hFT z hz (by linarith)
    rw [show r + ⊥ = r from add_zero r] at h1 ⊢
    exact h1.le
  have hp := hLT.tip.2
  have hLr := landing_map h hr0 (hall r hr2) hrn
  have hF := hLr.plate
  have hVc : Continuous b.toDrive.realDriver := hb.drv.comp continuous_real_toNNReal
  have hV0 : b.toDrive.realDriver 0 = 0 := by
    show b.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]; exact hb.zero
  have hVM : ∀ s ∈ Icc (0 : ℝ) u, |b.toDrive.realDriver s| ≤ m := fun s hs =>
    hM _ (Real.toNNReal_le_iff_le_coe.2 hs.2)
  have hKb : fwdHull b.toDrive.realDriver u ⊆ closedBall 0 (4 * m) :=
    (QuantumZipper.CaraR.fwdHull_subset_closedBall hVc (show (0 : ℝ) < u from hu0) hVM).trans
      (closedBall_subset_closedBall (by linarith))
  have hKH : fwdHull b.toDrive.realDriver u ⊆ QuantumZipper.H := fun z hz => hz.1
  have hHb : QuantumZipper.H ⊆ Hbar := fun z hz => (show (0 : ℝ) < z.im from hz).le
  have hclH : closure QuantumZipper.H = Hbar := QuantumZipper.CA.Car.closure_H_eq_Hbar
  have hoff : ∀ z ∈ QuantumZipper.H \ fwdHull b.toDrive.realDriver u, ‖z‖ < 3 / 4 * ρ₁ →
      ‖zipMap a r z - a.η (r + u)‖ < ε := by
    intro z hz hzn
    have h1 := norm_fwdMap_sub_self_le hVc hV0 u.coe_nonneg hVM hz ⟨u.coe_nonneg, le_rfl⟩
    have h2 : fwdMap b.toDrive.realDriver u z ∈ QuantumZipper.H :=
      Ito.im_fwdMap_pos hVc u.coe_nonneg hz ⟨u.coe_nonneg, le_rfl⟩
    have h3 : ‖fwdMap b.toDrive.realDriver u z‖ < ρ₁ := by
      linarith [norm_le_norm_add_norm_sub' (fwdMap b.toDrive.realDriver u z) z]
    have h4 := hFT _ (hHb h2) h3
    rwa [zip_eq h (hall _ le_rfl) h2, unzip_shift' h hb (hballt u le_rfl) h2,
      show b.unzip u (fwdMap b.toDrive.realDriver u z) = z from
        QuantumZipper.RS.fwdMapInv_fwdMap hVc hV0 u.coe_nonneg hz, ← zip_eq h (hall _ hr2) hz.1] at h4
  have hA : ∀ z ∈ Hbar, z ∈ closure (QuantumZipper.H \ fwdHull b.toDrive.realDriver u) →
      ‖z‖ ≤ ρ₁ / 2 → ‖zipMap a r z - a.η (r + u)‖ ≤ ε := by
    intro z hz hzc hzn
    have h1 := isOpen_ball.inter_closure (s := ball (0 : ℂ) (3 / 4 * ρ₁))
      ⟨mem_ball_zero_iff.2 (by linarith), hzc⟩
    have h2 := ((hF.cont z hz).mono fun y hy => hHb hy.2.1).mem_closure_image h1
    have h3 : zipMap a r z ∈ closedBall (a.η (r + u)) ε := by
      refine closure_minimal ?_ isClosed_closedBall h2
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_closedBall, dist_eq_norm]
      exact (hoff y hy.2 (mem_ball_zero_iff.1 hy.1)).le
    rwa [mem_closedBall, dist_eq_norm] at h3
  have hin : MapsTo (zipMap a r) (fwdHull b.toDrive.realDriver u)
      (fwdHull a.toDrive.realDriver (r + u : ℝ≥0)) := by
    intro k hk
    have hkH := hKH hk
    by_contra hcon
    have h1 := hF.up hkH
    have h2 : fwdMap a.toDrive.realDriver (r + u : ℝ≥0) (zipMap a r k) ∈ QuantumZipper.H :=
      Ito.im_fwdMap_pos (drv_cont h) (r + u).coe_nonneg ⟨h1, hcon⟩ ⟨(r + u).coe_nonneg, le_rfl⟩
    have h3 := unzip_shift' h hb (hballt u le_rfl) h2
    rw [show a.unzip (r + u) (fwdMap a.toDrive.realDriver (r + u : ℝ≥0) (zipMap a r k)) = zipMap a r k
      from QuantumZipper.RS.fwdMapInv_fwdMap (drv_cont h) (drv_zero h) (r + u).coe_nonneg ⟨h1, hcon⟩]
      at h3
    have h4 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hVc hV0 u.coe_nonneg h2
    rw [← zip_eq h (hall r hr2) (show b.unzip u _ ∈ QuantumZipper.H from h4.1)] at h3
    exact h4.2 (hF.inj hkH h4.1 h3 ▸ hk)
  intro z hz hzn
  by_cases hzc : z ∈ closure (QuantumZipper.H \ fwdHull b.toDrive.realDriver u)
  · exact hA z hz hzc hzn
  have hzK : z ∈ closure (fwdHull b.toDrive.realDriver u) := by
    have h1 : z ∈ closure QuantumZipper.H := by rw [hclH]; exact hz
    rw [← Set.union_sdiff_cancel hKH, closure_union] at h1
    exact h1.resolve_right hzc
  have hKb' : closure (fwdHull b.toDrive.realDriver u) ⊆ Hbar := by
    rw [← hclH]; exact closure_mono hKH
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => zipMap a r z - a.η (r + u))
    (isBounded_closedBall.subset hKb)
    ⟨(hF.hol.mono hKH).sub_const _, (hF.cont.mono hKb').sub continuousOn_const⟩ (fun ζ hζ => ?_) hzK
  rw [frontier_eq_closure_inter_closure] at hζ
  have hζb := hKb' hζ.1
  by_cases hζc : ζ ∈ closure (QuantumZipper.H \ fwdHull b.toDrive.realDriver u)
  · refine hA ζ hζb hζc ?_
    have h1 := closure_minimal hKb isClosed_closedBall hζ.1
    rw [mem_closedBall_zero_iff] at h1
    linarith
  have him : ζ.im = 0 := by
    by_contra h1
    have h2 : ζ ∈ QuantumZipper.H := lt_of_le_of_ne hζb (Ne.symm h1)
    exact hζc (QuantumZipper.isOpen_H.inter_closure ⟨h2, hζ.2⟩)
  have hx : ζ = (ζ.re : ℂ) := Complex.ext (Complex.ofReal_re _).symm (him.trans (Complex.ofReal_im _).symm)
  have hrT := (hsub ⟨hr1, hr2⟩).2.2
  show ‖zipMap a r ζ - a.η (r + u)‖ ≤ ε
  rcases neg_or_pos e ζ.re with h0 | ⟨t, ht, h0⟩ | ⟨t, ht, h0⟩
  · rw [hx, h0, Complex.ofReal_zero, hLr.zero]; exact hrT.le
  · exfalso
    rw [hx, h0] at hζ
    obtain ⟨v, hvu, h1, -⟩ := passed hb.gen hb.drv hb.zero hbi (hballt u le_rfl).le (ray_of ht) hζ.1
    refine later_miss h hr0 (hallt r hr2) hb hrn v ((ENNReal.coe_le_coe.2 hvu).trans_lt (hballt u le_rfl)).le
      (fun x hx => he (r + v) ⟨hr1b.trans (le_add_of_nonneg_right bot_le), add_le_add_right hvu r⟩ x hx) h1.2.1 (Complex.ext (Complex.ofReal_re _).symm ?_)
    rw [h1.1, Complex.ofReal_im]
  · obtain ⟨y, hy, h1⟩ := hbk t ht
    have h2 : zipMap a r ζ ∈ closure (fwdHull a.toDrive.realDriver (r + u : ℝ≥0)) := by
      refine closure_mono hin.image_subset ?_
      exact ((hF.cont ζ hζb).mono (hKH.trans hHb)).mem_closure_image hζ.1
    rw [hx, h0, h1] at h2 ⊢
    rcases eq_or_lt_of_le ((abs_nonneg _).trans hy) with hy0 | hy0
    · have h3 : |(a.η r).re| = 0 := le_antisymm (hy0 ▸ hy) (abs_nonneg _)
      have h4 := hLr.tip.2
      rw [h3] at h4
      rw [← hy0, ← h4]; exact hrT.le
    obtain ⟨v, hv, h3, h4⟩ := passed h.gen h.fr.1 h.zero h.inj hTl.le (opp_ray_of hy0) h2
    rw [abs_neg, side_abs, abs_of_pos hy0] at h4
    have h5 : |(a.η v).re| ≤ |(a.η (r + u)).re| := by
      rcases hv.eq_or_lt with h6 | h6
      · rw [h6]
      · have h7 := hn.2.2 v h6 h3.1
        rw [← abs_ray h3.2.1, ← abs_ray hn.2.1] at h7
        exact h7.le
    have h6 := hLr.tip.2
    rw [hp] at hrT ⊢
    rw [h6] at hrT
    have key : ∀ y y' : ℝ, ‖((-(e.sign * y) : ℝ) : ℂ) - ((-(e.sign * y') : ℝ) : ℂ)‖ = |y - y'| := by
      intro y y'
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show -(e.sign * y) - -(e.sign * y') = -(e.sign * (y - y')) by ring, abs_neg, side_abs]
    rw [key] at hrT ⊢
    have h7 := h4.trans h5
    rw [abs_of_nonpos (by linarith)]
    have h8 := (neg_le_abs _).trans_lt hrT
    linarith

end IGBlueprint.Lib.N72_8Fin.Tlg
