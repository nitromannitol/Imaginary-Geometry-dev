import IGBlueprint.Lib.N37_4FinBnkAppA
import IGBlueprint.Lib.N37_4FinBnkStp
import IGBlueprint.Lib.N33_1FinIDom
import IGBlueprint.Lib.N33_1FinIChr
import IGBlueprint.Lib.N56_4FinAsm
import QuantumZipper.Proofs.Thm18.ASepCentre
import QuantumZipper.Proofs.Zipper.TipXE0Hcap

/-!
# Node 37.4, part `Approach`: a good driver

`flow_lower`: a closed set off the slit stays off the origin of the chordal chart. `disk_lower`: the same in the disk. `det_driver`: if `K` does not
separate the start from `0` then there is a continuous driver for which all points near `K` stay off the driver point up to a given time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open QuantumZipper (fwdMap fwdHull logDerivFwd H)
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (ck tm Blow rW rTh rA rC dh hd dh_mem hd_mem hd_dh one_sub_ne dl)

/-- The flow of `y` stays at distance `d` from the driver point up to `T`. -/
def AppGood (U : Angle) (T : ℝ≥0) (d : ℝ) (y : ℂ) : Prop :=
  ∃ ζ : ℝ → ℂ, DiskSol U T y ζ ∧ ∀ t ∈ Icc 0 (T : ℝ), d ≤ ‖ζ t - cis (U t.toNNReal)‖

theorem flow_lower {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {S A : Set ℂ} (hS : IsClosed S) (hS0 : (0 : ℂ) ∈ S) (hA : IsClosed A)
    (hAH : ∀ z ∈ A, 0 ≤ z.im) (hSA : Disjoint S A) {t : ℝ} (ht : 0 ≤ t) (hh : fwdHull W t ⊆ S) :
    ∃ c > 0, ∀ z ∈ A, z ∈ H → ∀ r ∈ Icc 0 t, c ≤ ‖fwdMap W r z‖ := by
  obtain ⟨C, hC0, hC⟩ := QuantumZipper.TipXE.exists_fwdMap_disp_le hW hW0 ht
  have hal : ∀ z ∈ A, N5_4Fin.Alive W z t := fun z hz => by
    have hzS : z ∉ S := fun h => disjoint_left.1 hSA h hz
    rcases N5_4Fin.mem_H_or_real (hAH z hz) with h | h
    · exact QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull ht h fun h' => hzS (hh h')
    · rw [h] at hzS ⊢
      refine N5_4Fin.Alive.of_real hW (fun h0 => hzS ?_) ht fun h' => hzS (closure_minimal hh hS h')
      rw [h0, hW0]; simpa using hS0
  obtain ⟨m, hm, hK⟩ := QuantumZipper.ASep.exists_fwdMap_lower hW hW0 ht ((isCompact_closedBall (0 : ℂ) (C + 1)).inter_left hA) fun z hz => hal z hz.1
  refine ⟨min m 1, lt_min hm one_pos, fun z hz hzH r hr => ?_⟩
  by_cases h : z ∈ closedBall (0 : ℂ) (C + 1)
  · exact (min_le_left _ _).trans (hK z ⟨hz, h⟩ r hr)
  · have h1 := hC z ⟨hzH, (hal z hz).notMem hW ht⟩ r hr
    rw [mem_closedBall_zero_iff, not_le] at h
    have h2 := norm_sub_norm_le z (z - fwdMap W r z)
    rw [sub_sub_cancel, norm_sub_rev z] at h2
    exact (min_le_right _ _).trans (by linarith)

/-- The Moebius chart near the driver point. -/
theorem mob_lower {A c m B : ℝ} (hc : 0 < c) (hm : 0 < m) (hB : 0 < B) (hA : A ≤ B) {p q g : ℂ} (hp : ‖p‖ = 1)
    (hpq : m ≤ ‖p - q‖) (hpg : p - g ≠ 0) (h : c ≤ A * ‖SW.cay p g - SW.cay p q‖) : min (m / 2) (c * m ^ 2 / (4 * B)) ≤ ‖g - q‖ := by
  by_contra! hn
  have h1 : ‖g - q‖ < m / 2 := hn.trans_le (min_le_left _ _)
  have h2 : ‖g - q‖ < c * m ^ 2 / (4 * B) := hn.trans_le (min_le_right _ _)
  have hpq0 : p - q ≠ 0 := norm_pos_iff.1 (hm.trans_le hpq)
  have h3 : m / 2 ≤ ‖p - g‖ := by
    have := norm_sub_norm_le (p - q) (g - q)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  have e : SW.cay p g - SW.cay p q = 2 * Complex.I * p * (g - q) / ((p - g) * (p - q)) := by
    unfold SW.cay; field_simp; ring
  rw [e, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, hp, Complex.norm_I, Complex.norm_two, mul_one, mul_one, mul_div_assoc'] at h
  have h4 : m / 2 * m ≤ ‖p - g‖ * ‖p - q‖ := mul_le_mul h3 hpq hm.le (norm_nonneg _)
  rw [le_div_iff₀ (by positivity)] at h
  have h5 : c * (m / 2 * m) ≤ B * (2 * ‖g - q‖) := (mul_le_mul_of_nonneg_left h4 hc.le).trans (h.trans
    (mul_le_mul_of_nonneg_right hA (by positivity)))
  rw [lt_div_iff₀ (by positivity)] at h2
  nlinarith

theorem disk_lower {W : ℝ → ℝ} {u : ℂ} {τ : ℝ} (h : Blow W u τ) (T : ℝ≥0) {A : Set ℂ} {c : ℝ} (hc : 0 < c)
    (hA : ∀ z ∈ A, z ∈ H → z ∉ fwdHull W (tm W u T) ∧ ∀ r ∈ Icc 0 (tm W u T), c ≤ ‖fwdMap W r z‖) :
    ∃ d > 0, ∀ y ∈ D, dh u y ∈ A → AppGood (rW W u) T d y := by
  have hzc := h.z_cont T T.2
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, T.2⟩
  have hpos : ∀ s ∈ Icc (0 : ℝ) T, 0 < (fwdMap W (tm W u s) u).im := fun s hs => h.im_pos hs.1
  have hn0 : ∀ s ∈ Icc (0 : ℝ) T, 0 < ‖fwdMap W (tm W u s) u‖ := fun s hs => norm_pos_iff.2 fun h0 => by
    have := hpos s hs; rw [h0] at this; simp at this
  obtain ⟨s₁, hs₁, hB⟩ := isCompact_Icc.exists_isMaxOn hne (Complex.continuous_im.comp_continuousOn hzc)
  obtain ⟨s₂, hs₂, hm⟩ := isCompact_Icc.exists_isMinOn hne
    ((Complex.continuous_im.comp_continuousOn hzc).div hzc.norm fun s hs => (hn0 s hs).ne')
  set B := (fwdMap W (tm W u s₁) u).im with hBd
  set m := (fwdMap W (tm W u s₂) u).im / ‖fwdMap W (tm W u s₂) u‖ with hmd
  have hB0 : 0 < B := hpos s₁ hs₁
  have hm0 : 0 < m := div_pos (hpos s₂ hs₂) (hn0 s₂ hs₂)
  refine ⟨min (2 * m / 2) (c * (2 * m) ^ 2 / (4 * B)), lt_min (by positivity) (by positivity), fun y hy hyA => ?_⟩
  obtain ⟨hyT, hyl⟩ := hA _ hyA (dh_mem h.mem hy)
  obtain ⟨ζ, hζ⟩ := (h.dom_iff T hy).2 hyT
  refine ⟨ζ, hζ, fun t ht => ?_⟩
  lift t to ℝ≥0 using ht.1
  rw [Real.toNNReal_coe]
  have hζt : DiskSol (rW W u) t y ζ := ⟨hζ.1, hζ.2.1.mono_left (Icc_subset_Icc_right ht.2),
    fun r hr => (hζ.2.2 r ⟨hr.1, hr.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)⟩
  have h1 := h.fwd_chart t ⟨ζ, hζt⟩
  rw [radialMap_eq hζt] at h1
  have hg := N33_1Fin.half_gap (W := W) (u := u) (t : ℝ) t.2
  rw [Real.toNNReal_coe] at hg
  have hsin : Real.sin ((rTh W u t - rW W u t) / 2) = (fwdMap W (tm W u t) u).im / ‖fwdMap W (tm W u t) u‖ := by
    rw [hg, Real.sin_pi_sub, Complex.sin_arg]
  have hmt : m ≤ (fwdMap W (tm W u t) u).im / ‖fwdMap W (tm W u t) u‖ := hm ht
  have hcay := SW.cay_cis (θ := rTh W u t) (a := rW W u t) (by rw [hsin]; exact (hm0.trans_le hmt).ne')
  have h2 : fwdMap W (tm W u t) (dh u y) = rA W u t * (SW.cay (cis (rTh W u t)) (ζ t) - SW.cay (cis (rTh W u t)) (cis (rW W u t))) := by
    rw [h1, SW.mob_eq, hcay, SW.zc, Real.toNNReal_coe]; push_cast; ring
  have hA0 : 0 ≤ rA W u t := (hpos t ht).le
  refine mob_lower (A := rA W u t) hc (by positivity) hB0 (hB ht) (p := cis (rTh W u t)) (SW.norm_cis' _) ?_ ?_ ?_
  · rw [← dist_eq_norm, N56_4Fin.cis_dist, hsin, abs_of_pos (hm0.trans_le hmt)]; linarith
  · intro h0
    have h3 := hζ.2.1 ht
    rw [← sub_eq_zero.1 h0] at h3
    have h4 : ‖cis (rTh W u t)‖ < 1 := by simpa [D] using h3
    rw [SW.norm_cis'] at h4; exact lt_irrefl _ h4
  · have h3 := hyl (tm W u t) (h.tm_mem ht)
    rwa [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA0] at h3

theorem disk_turn {W : Angle} {T : ℝ≥0} {d a : ℝ} {y : ℂ} (h : AppGood W T d (cis a * y)) : AppGood (fun t => W t - a) T d y := by
  obtain ⟨ζ, ⟨h0, hD, hd⟩, hl⟩ := h
  have hc : cis (-a) * cis a = 1 := by unfold cis; rw [← Complex.exp_add]; push_cast; simp
  have hadd : ∀ x z : ℝ, cis (x + z) = cis x * cis z := fun x z => by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  refine ⟨fun t => cis (-a) * ζ t, ⟨by show cis (-a) * ζ 0 = y; rw [h0, ← mul_assoc, hc, one_mul], fun t ht => ?_, fun t ht => ?_⟩, fun t ht => ?_⟩
  · have := hD ht
    simp only [D, mem_ball_zero_iff] at this ⊢
    rwa [norm_mul, SW.norm_cis', one_mul]
  · refine ((hd t ht).const_mul (cis (-a))).congr_deriv ?_
    have e : cis (-a) * ζ t * cis (-(W t.toNNReal - a)) = ζ t * cis (-W t.toNNReal) := by
      rw [show -(W t.toNNReal - a) = -W t.toNNReal + a by ring, hadd]
      linear_combination (ζ t * cis (-W t.toNNReal)) * hc
    rw [e]; ring
  · have e : cis (-a) * ζ t - cis (W t.toNNReal - a) = cis (-a) * (ζ t - cis (W t.toNNReal)) := by
      rw [show W t.toNNReal - a = -a + W t.toNNReal by ring, hadd]; ring
    show d ≤ ‖cis (-a) * ζ t - cis (W t.toNNReal - a)‖
    rw [e, norm_mul, SW.norm_cis', one_mul]
    exact hl t ht

theorem rW_start {W : ℝ → ℝ} {τ : ℝ} (h : Blow W Complex.I τ) : rW W Complex.I 0 = π := by
  have h1 : fwdMap W 0 Complex.I = Complex.I := QuantumZipper.TipXE.fwdMap_zero_eq h.cont h.zero le_rfl (h.live 0 le_rfl h.pos)
  have h2 : dl W Complex.I 0 = 0 := by simp [dl, logDerivFwd]
  unfold rW
  rw [NNReal.coe_zero, h.tm_zero, h1, h2, Complex.arg_I]; ring

theorem hd_cont : ContinuousOn (hd Complex.I) {z : ℂ | 0 ≤ z.im} := fun z hz => by
  refine ContinuousAt.continuousWithinAt ?_
  unfold hd
  refine (by fun_prop : ContinuousAt (fun y : ℂ => y - Complex.I) z).div (by fun_prop) fun h => ?_
  have h1 := congrArg Complex.im h
  have h2 : 0 ≤ z.im := hz
  simp at h1
  linarith

/-- **A good driver.** -/
theorem det_driver {K : Set ℂ} (hK : IsCompact K) {w : ℝ} (hw : Opn K w) (T : ℝ≥0) :
    ∃ U : Angle, Continuous U ∧ U 0 = w ∧ ∃ d > 0, ∀ z ∈ K, ∀ᶠ y in 𝓝[D] z, AppGood U T d y := by
  obtain ⟨γ, hγ, hγ0, hγ1, hwK, hγK⟩ := hw
  set a : ℝ := π - w with ha
  have hcw : cis a * cis w = -1 := by
    unfold cis; rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ha, sub_add_cancel, Complex.exp_pi_mul_I]
  have hca : cis a ≠ 0 := norm_pos_iff.1 (by rw [SW.norm_cis']; exact one_pos)
  -- the turned curve and a closed neighbourhood of the turned set
  set G : Set ℂ := (fun t => cis a * γ t) '' Icc 0 1
  have hγc : ContinuousOn (fun t => cis a * γ t) (Icc 0 1) := continuousOn_const.mul hγ
  have hdis : Disjoint ((cis a * ·) '' K) G := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨t, ht, e⟩
    have e' : γ t = z := mul_left_cancel₀ hca e
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hγ0] at e'; exact hwK (e' ▸ hz)
    · exact (hγK t ⟨h, ht.2⟩).2 (e' ▸ hz)
  obtain ⟨δ, hδ, hdδ⟩ := hdis.exists_cthickenings (hK.image (continuous_const.mul continuous_id)) (isCompact_Icc.image_of_continuousOn hγc).isClosed
  set K' := cthickening δ ((cis a * ·) '' K)
  have hGK : ∀ t ∈ Icc (0 : ℝ) 1, cis a * γ t ∉ K' := fun t ht h =>
    disjoint_left.1 hdδ h (self_subset_cthickening _ ⟨t, ht, rfl⟩)
  set A : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ hd Complex.I ⁻¹' K' with hAd
  have hAc : IsClosed A := hd_cont.preimage_isClosed_of_isClosed (isClosed_le continuous_const Complex.continuous_im) isClosed_cthickening
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hA0 : (0 : ℂ) ∉ A := fun h => by
    refine hGK 0 ⟨le_rfl, zero_le_one⟩ ?_
    have h1 : hd Complex.I 0 ∈ K' := h.2
    rw [hγ0, hcw]
    have e : hd Complex.I 0 = -1 := by simp [hd]
    rwa [e] at h1
  have hD : ∀ t ∈ Ioc (0 : ℝ) 1, cis a * γ t ∈ D := fun t ht => by
    have := (hγK t ht).1
    simp only [D, mem_ball_zero_iff] at this ⊢
    rwa [norm_mul, SW.norm_cis', one_mul]
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, 1 - cis a * γ t ≠ 0 := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hγ0, hcw]; norm_num
    · exact one_sub_ne (hD t ⟨h, ht.2⟩)
  have hc' : ContinuousOn (fun t => dh Complex.I (cis a * γ t)) (Icc 0 1) := by
    unfold dh
    exact (continuousOn_const.sub (hγc.mul continuousOn_const)).div (continuousOn_const.sub hγc) hne
  obtain ⟨V, τ, S, hB, hS, hS0, hSA, hSh⟩ := slit_blow hAc hA0 hc'
    (by simp only [hγ0, hcw]; simp [dh]) fun t ht => ⟨dh_mem hI (hD t ht), fun h => by
      have h1 : hd Complex.I (dh Complex.I (cis a * γ t)) ∈ K' := h.2
      rw [hd_dh hI (hne t (Ioc_subset_Icc_self ht))] at h1
      exact hGK t (Ioc_subset_Icc_self ht) h1⟩
  have e1 : dh Complex.I (cis a * γ 1) = Complex.I := by simp [dh, hγ1]
  rw [e1] at hB
  have hT0 := hB.tm_nonneg T.2
  have hTh := hSh _ (hB.tm_lt T.2)
  obtain ⟨c, hc, hcl⟩ := flow_lower hB.cont hB.zero hS hS0 hAc (fun z hz => hz.1) hSA hT0 hTh
  obtain ⟨d, hd0, hdl⟩ := disk_lower hB T hc fun z hz hzH => ⟨fun h => disjoint_left.1 hSA (hTh h) hz, hcl z hz hzH⟩
  refine ⟨fun t => rW V Complex.I t - a, hB.rW_cont.sub continuous_const, ?_, d, hd0, fun z hz => ?_⟩
  · show rW V Complex.I 0 - a = w
    rw [rW_start hB, ha]; ring
  · have h1 : ∀ᶠ y in 𝓝 z, cis a * y ∈ K' := by
      have h2 : Tendsto (fun y => cis a * y) (𝓝 z) (𝓝 (cis a * z)) := (continuous_const.mul continuous_id).tendsto z
      exact h2 (Filter.mem_of_superset (isOpen_thickening.mem_nhds (self_subset_thickening hδ _ (mem_image_of_mem _ hz))) (thickening_subset_cthickening _ _))
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy hyD
    have hyD' : cis a * y ∈ D := by
      simp only [D, mem_ball_zero_iff] at hyD ⊢
      rwa [norm_mul, SW.norm_cis', one_mul]
    refine disk_turn (hdl _ hyD' ⟨(show 0 < (dh Complex.I (cis a * y)).im from dh_mem hI hyD').le, ?_⟩)
    show hd Complex.I (dh Complex.I (cis a * y)) ∈ K'
    rwa [hd_dh hI (one_sub_ne hyD')]

end IGBlueprint.Lib.N37_4Fin
