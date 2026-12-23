import IGBlueprint.Lib.N29_4FinTail

/-! # Node 29.4: far-field estimates for the hulls of a path

`M` bounds the path on `[0, t]`. High up in `H` the mapping-out functions, the logarithms of their
derivatives and the capacity move at a comparable speed. -/

set_option autoImplicit false
noncomputable section

open Complex Set Metric Filter Topology
open scoped ComplexConjugate NNReal

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Sec7
local notation "QH" => QuantumZipper.H

variable {a : HalfPath} {s t : ℝ≥0} {M : ℝ}

theorem Kf_subset (hM0 : 0 ≤ M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M) : Kf a t ⊆ closedBall 0 M := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  refine le_of_forall_gt_imp_ge_of_dense fun R hR => ?_
  have hsub : closure (a.η '' Icc 0 t) ⊆ ball 0 R := by
    refine (closure_minimal ?_ isClosed_closedBall).trans (closedBall_subset_ball hR)
    rintro _ ⟨s, hs, rfl⟩
    exact mem_closedBall_zero_iff.2 (hM s hs.2)
  exact (mem_ball_zero_iff.1 (fillH_subset_ball (hM0.trans_lt hR) hsub hz)).le

theorem im_le_norm {z : ℂ} : z.im ≤ ‖z‖ := (le_abs_self _).trans (abs_im_le_norm z)

theorem mem_ext (hM0 : 0 ≤ M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M) {z : ℂ} (hz : 0 < z.im) (h : M < ‖z‖) :
    z ∈ QH \ Kf a t :=
  ⟨hz, fun hk => absurd (mem_closedBall_zero_iff.1 (Kf_subset hM0 hM hk)) (not_le.2 h)⟩

theorem mem_ext' (ha : a.valid) (hM0 : 0 ≤ M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M) {z : ℂ} (hz : 0 < z.im)
    (h : M < ‖z‖) : z ∈ a.exterior t := by rw [ext_eq ha]; exact mem_ext hM0 hM hz h

theorem Kf_mono (h : s ≤ t) : Kf a s ⊆ Kf a t :=
  fillH_mono (image_mono (Icc_subset_Icc le_rfl h))

section
variable (ha : a.valid) (hM0 : 0 < M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M)
include ha hM0 hM

theorem far_sub {z : ℂ} (hz : 0 < z.im) (h : 4 * M ≤ ‖z‖) : ‖Gf a t z - z‖ ≤ M := by
  refine IsMapOut.norm_sub_le_of_four_mul_le (x := 0) (hull ha t) (mapOut ha t) hM0 ?_ hz
    (by simpa using h)
  simpa using Kf_subset hM0.le hM

theorem far_exp {z : ℂ} (hz : 0 < z.im) (h : 4 * M ≤ ‖z‖) :
    ‖Gf a t z - z - 2 * (a.cap t : ℂ) / z‖ ≤ 24 * M * a.cap t / ‖z‖ ^ 2 := by
  have := IsMapOut.norm_sub_sub_hcap_div_le (x := 0) (hull ha t) (mapOut ha t) hM0
    (by simpa using Kf_subset hM0.le hM) hz (by simpa using h)
  rw [← two_cap ha t] at this
  simp only [ofReal_zero, sub_zero, ofReal_mul, ofReal_ofNat] at this
  refine this.trans (le_of_eq ?_)
  ring

theorem two_cap_le : 2 * (a.cap t : ℝ) ≤ M ^ 2 := by
  rw [two_cap ha t]
  exact HPHull.hcap_le_rad_sq (x := 0) _ (by simpa using Kf_subset hM0.le hM)

theorem im_far {z : ℂ} (hz : 4 * M ≤ z.im) : z.im - M ≤ (Gf a t z).im := by
  have h1 := far_sub ha hM0 hM (by linarith) (hz.trans im_le_norm)
  have h2 := (abs_im_le_norm (Gf a t z - z)).trans h1
  rw [sub_im] at h2
  linarith [(abs_le.1 h2).1]

/-- The increment of the chain as a small hull, seen through the earlier map. -/
theorem incr_hull (hst : s ≤ t) :
    ∃ C : Set ℂ, ∃ hC : IsHPHull C, C ⊆ closedBall 0 (6 * M) ∧
      HPHull.hcap ⟨C, hC⟩ = 2 * ((a.cap t : ℝ) - a.cap s) ∧
      (∀ z ∈ QH \ Kf a t, Gf a s z ∈ QH \ C ∧ Gf a t z = ConformalImage.mapOut C (Gf a s z) ∧
        Lf a t z = canonDerivLog C (Gf a s z) + Lf a s z) := by
  have hg := mapOut ha s
  have hAB := Kf_mono (a := a) hst
  have hC := hg.isHPHull_image (hull ha s) (hull ha t) hAB
  have hMs : ∀ u ≤ s, ‖a.η u‖ ≤ M := fun u hu => hM u (hu.trans hst)
  have hgC := ConformalImage.isMapOut_mapOut hC
  have hcomp := hg.comp (hull ha s) (hull ha t) hAB hgC
  have heq := hcomp.eqOn (hull ha t) (mapOut ha t)
  have hLc := (canon ha s).comp (hull ha s) (hull ha t) hAB hg hgC
    (isCanonicalDerivLog_canonDerivLog hC)
  have hLeq := (hLc.congr (hull ha t) heq).eqOn (canon ha t) (hull ha t) (mapOut ha t)
  refine ⟨_, hC, ?_, ?_, fun z hz => ⟨?_, (heq hz).symm, (hLeq hz).symm⟩⟩
  · rintro _ ⟨v, hv, rfl⟩
    have h1 := IsMapOut.norm_sub_center_le (x := 0) (hull ha s) hg hM0
      (by simpa using Kf_subset hM0.le hMs) (v := v) ⟨hv.1.1, hv.2⟩
    have h2 := mem_closedBall_zero_iff.1 (Kf_subset hM0.le hM hv.1)
    rw [mem_closedBall_zero_iff]
    simp only [ofReal_zero, sub_zero] at h1
    linarith
  · have := HPHull.hcap_eq_add (A := ⟨Kf a s, hull ha s⟩) (B := ⟨Kf a t, hull ha t⟩) hAB hg
    rw [← two_cap ha, ← two_cap ha] at this
    linarith
  · have hz' : z ∈ QH \ Kf a s := ⟨hz.1, fun h => hz.2 (hAB h)⟩
    refine ⟨hg.1.2.mapsTo hz', ?_⟩
    rintro ⟨v, hv, hvz⟩
    exact hz.2 (hg.1.2.injOn ⟨hv.1.1, hv.2⟩ hz' hvz ▸ hv.1)

end

/-- A hull of capacity `2 δ` in the ball of radius `6 M` moves the high points by `δ / (3 M)`. -/
theorem small_sub {C : Set ℂ} (hC : IsHPHull C) (hM0 : 0 < M) (hCM : C ⊆ closedBall 0 (6 * M))
    {δ : ℝ} (hδ : HPHull.hcap ⟨C, hC⟩ = 2 * δ) {w : ℂ} (hw : 24 * M ≤ w.im) :
    ‖ConformalImage.mapOut C w - w‖ ≤ δ / (3 * M) := by
  have hwi : 0 < w.im := by linarith
  have hwn : 24 * M ≤ ‖w‖ := hw.trans im_le_norm
  have hw0 : 0 < ‖w‖ := by linarith
  have hδ0 : 0 ≤ δ := by have := HPHull.hcap_nonneg ⟨C, hC⟩; linarith
  have h := IsMapOut.norm_sub_sub_hcap_div_le (x := 0) hC (ConformalImage.isMapOut_mapOut hC)
    (by positivity : 0 < 6 * M) (by simpa using hCM) hwi (by simp; linarith)
  rw [hδ] at h
  simp only [ofReal_zero, sub_zero] at h
  have h1 : ‖((2 * δ : ℝ) : ℂ) / w‖ = 2 * δ / ‖w‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 : ‖ConformalImage.mapOut C w - w‖ ≤
      12 * (6 * M) * (2 * δ) / ‖w‖ ^ 2 + 2 * δ / ‖w‖ := by
    rw [← h1]
    calc _ = ‖(ConformalImage.mapOut C w - w - ((2 * δ : ℝ) : ℂ) / w) + ((2 * δ : ℝ) : ℂ) / w‖ := by
          ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
  have h3 : 12 * (6 * M) * (2 * δ) / ‖w‖ ^ 2 ≤ 6 * δ / ‖w‖ := by
    rw [div_le_div_iff₀ (by positivity) hw0]
    have : 144 * M * δ * ‖w‖ ≤ 6 * δ * ‖w‖ * ‖w‖ := by nlinarith [mul_nonneg hδ0 hw0.le]
    nlinarith
  have h4 : 8 * δ / ‖w‖ ≤ δ / (3 * M) := by
    rw [div_le_div_iff₀ hw0 (by positivity)]
    nlinarith
  calc _ ≤ 6 * δ / ‖w‖ + 2 * δ / ‖w‖ := h2.trans (by gcongr)
    _ = 8 * δ / ‖w‖ := by ring
    _ ≤ _ := h4

theorem small_log {C : Set ℂ} (hC : IsHPHull C) (hM0 : 0 < M) (hCM : C ⊆ closedBall 0 (6 * M))
    {δ : ℝ} (hδ : HPHull.hcap ⟨C, hC⟩ = 2 * δ) (hδM : δ ≤ M ^ 2 / 2) {w : ℂ} (hw : 49 * M ≤ w.im) :
    ‖canonDerivLog C w‖ ≤ 2 * δ / (3 * M ^ 2) := by
  have hg := ConformalImage.isMapOut_mapOut hC
  have hsub : ∀ v ∈ closedBall w M, 24 * M ≤ v.im := fun v hv => by
    have h1 := (abs_im_le_norm (v - w)).trans (mem_closedBall_iff_norm.1 hv)
    rw [sub_im] at h1
    linarith [(abs_le.1 h1).1]
  have hD : closedBall w M ⊆ QH \ C := fun v hv => by
    have h1 := hsub v hv
    refine ⟨show 0 < v.im by linarith, fun hvC => ?_⟩
    have h2 := mem_closedBall_zero_iff.1 (hCM hvC)
    linarith [im_le_norm (z := v)]
  have hd : DifferentiableOn ℂ (fun u => ConformalImage.mapOut C u - u) (QH \ C) :=
    hg.1.1.sub differentiableOn_id
  have hCa := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hM0 (hd.diffContOnCl_ball hD)
    (fun u hu => small_sub hC hM0 hCM hδ (hsub u (sphere_subset_closedBall hu)))
  have hwD : QH \ C ∈ 𝓝 w := mem_of_superset (closedBall_mem_nhds w hM0) hD
  have e : deriv (fun u => ConformalImage.mapOut C u - u) w =
      deriv (ConformalImage.mapOut C) w - 1 :=
    ((hg.1.1.differentiableAt hwD).hasDerivAt.sub (hasDerivAt_id' w)).deriv
  rw [e] at hCa
  have h2 : δ / (3 * M) / M = δ / (3 * M ^ 2) := by field_simp
  rw [h2] at hCa
  have h3 : δ / (3 * M ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg M]
  rw [(isCanonicalDerivLog_canonDerivLog hC).eq_log hC hg (by positivity : 0 < 6 * M) hCM
    (by linarith)]
  refine (norm_log_le (hCa.trans h3)).trans ?_
  calc _ ≤ 2 * (δ / (3 * M ^ 2)) := by gcongr
    _ = _ := by ring

section
variable (ha : a.valid) (hM0 : 1 ≤ M) (hM : ∀ s ≤ t, ‖a.η s‖ ≤ M)
include ha hM0 hM

theorem cap_mono' (hst : s ≤ t) : (a.cap s : ℝ) ≤ a.cap t :=
  NNReal.coe_le_coe.2 ((n29_3 a ha).2.2.2.1 hst)

theorem im_far' (hst : s ≤ t) {z : ℂ} (hz : 50 * M ≤ z.im) : 49 * M ≤ (Gf a s z).im := by
  have := im_far ha (by linarith : (0:ℝ) < M) (fun u hu => hM u (hu.trans hst)) (z := z)
    (by linarith)
  linarith

/-- **Increments of the maps** are controlled by the capacity. -/
theorem inc_map (hst : s ≤ t) {z : ℂ} (hz : 50 * M ≤ z.im) :
    ‖Gf a t z - Gf a s z‖ ≤ (a.cap t : ℝ) - a.cap s := by
  have hM' : 0 < M := by linarith
  obtain ⟨C, hC, hCM, hcap, h⟩ := incr_hull ha hM' hM hst
  have hzm : z ∈ QH \ Kf a t := mem_ext hM'.le hM (by linarith) (by linarith [im_le_norm (z := z)])
  rw [(h z hzm).2.1]
  have h1 := small_sub hC hM' hCM hcap (w := Gf a s z) (by linarith [im_far' ha hM0 hM hst hz])
  have h2 := cap_mono' ha hM0 hM hst
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Increments of the derivative logarithms.** -/
theorem inc_log (hst : s ≤ t) {z : ℂ} (hz : 50 * M ≤ z.im) :
    ‖Lf a t z - Lf a s z‖ ≤ (a.cap t : ℝ) - a.cap s := by
  have hM' : 0 < M := by linarith
  obtain ⟨C, hC, hCM, hcap, h⟩ := incr_hull ha hM' hM hst
  have hzm : z ∈ QH \ Kf a t := mem_ext hM'.le hM (by linarith) (by linarith [im_le_norm (z := z)])
  rw [(h z hzm).2.2, add_sub_cancel_right]
  have h2 := cap_mono' ha hM0 hM hst
  have h3 := two_cap_le ha hM' hM
  have h4 : (0:ℝ) ≤ a.cap s := NNReal.coe_nonneg _
  refine (small_log hC hM' hCM hcap (by linarith) (im_far' ha hM0 hM hst hz)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (M - 1)]

/-- The logarithm of the derivative decays quadratically. -/
theorem log_far {z : ℂ} (hz : 50 * M ≤ z.im) : ‖Lf a t z‖ ≤ 64 * M ^ 2 / z.im ^ 2 := by
  have hM' : 0 < M := by linarith
  have hzi : 0 < z.im := by linarith
  have hκ := two_cap_le ha hM' hM
  have hκ0 : (0:ℝ) ≤ a.cap t := NNReal.coe_nonneg _
  have hg := mapOut ha t
  have him : ∀ v ∈ closedBall z (z.im / 2), z.im / 2 ≤ v.im := fun v hv => by
    have h1 := (abs_im_le_norm (v - z)).trans (mem_closedBall_iff_norm.1 hv)
    rw [sub_im] at h1
    linarith [(abs_le.1 h1).1]
  have hD : closedBall z (z.im / 2) ⊆ QH \ Kf a t := fun v hv =>
    mem_ext hM'.le hM (by linarith [him v hv]) (by linarith [him v hv, im_le_norm (z := v)])
  have hbd : ∀ v ∈ closedBall z (z.im / 2), ‖Gf a t v - v‖ ≤ 16 * a.cap t / z.im := fun v hv => by
    have h1 := him v hv
    have h2 : z.im / 2 ≤ ‖v‖ := h1.trans im_le_norm
    have hv0 : 0 < ‖v‖ := by linarith
    have h3 := far_exp ha hM' hM (z := v) (by linarith) (by linarith)
    have h4 : ‖2 * (a.cap t : ℂ) / v‖ = 2 * a.cap t / ‖v‖ := by
      rw [norm_div, norm_mul, Complex.norm_ofNat]; simp
    have h5 : ‖Gf a t v - v‖ ≤ 24 * M * a.cap t / ‖v‖ ^ 2 + 2 * a.cap t / ‖v‖ := by
      rw [← h4]
      calc _ = ‖(Gf a t v - v - 2 * (a.cap t : ℂ) / v) + 2 * (a.cap t : ℂ) / v‖ := by ring_nf
        _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
    have h6 : 24 * M * a.cap t / ‖v‖ ^ 2 ≤ 6 * a.cap t / ‖v‖ := by
      rw [div_le_div_iff₀ (by positivity) hv0]
      have : 24 * M * (a.cap t * ‖v‖) ≤ 6 * ‖v‖ * (a.cap t * ‖v‖) := by
        have : 24 * M ≤ 6 * ‖v‖ := by linarith
        exact mul_le_mul_of_nonneg_right this (by positivity)
      nlinarith
    calc _ ≤ 6 * a.cap t / ‖v‖ + 2 * a.cap t / ‖v‖ := h5.trans (by gcongr)
      _ = 8 * a.cap t / ‖v‖ := by ring
      _ ≤ 8 * a.cap t / (z.im / 2) := by gcongr
      _ = _ := by field_simp; ring
  have hd : DifferentiableOn ℂ (fun u => Gf a t u - u) (QH \ Kf a t) := hg.1.1.sub differentiableOn_id
  have hCa := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hzi)
    (hd.diffContOnCl_ball hD) (fun u hu => hbd u (sphere_subset_closedBall hu))
  have hwD : QH \ Kf a t ∈ 𝓝 z := mem_of_superset (closedBall_mem_nhds z (half_pos hzi)) hD
  have e : deriv (fun u => Gf a t u - u) z = deriv (Gf a t) z - 1 :=
    ((hg.1.1.differentiableAt hwD).hasDerivAt.sub (hasDerivAt_id' z)).deriv
  rw [e] at hCa
  have h7 : 16 * (a.cap t : ℝ) / z.im / (z.im / 2) = 32 * a.cap t / z.im ^ 2 := by field_simp; ring
  rw [h7] at hCa
  have h8 : 32 * (a.cap t : ℝ) / z.im ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [(canon ha t).eq_log (hull ha t) hg hM' (Kf_subset hM'.le hM) (by linarith)]
  refine (norm_log_le (hCa.trans h8)).trans ?_
  calc _ ≤ 2 * (32 * (a.cap t : ℝ) / z.im ^ 2) := by gcongr
    _ = 64 * a.cap t / z.im ^ 2 := by ring
    _ ≤ _ := by gcongr; nlinarith [sq_nonneg M]

end

end IGBlueprint.Lib.N29_4Fin
