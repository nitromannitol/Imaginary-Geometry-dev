import IGBlueprint.Lib.ExtMillerWuFlow

/-!
# Miller–Wu, interior dimension: growth on the good event

After the time `u` at which the left point is above the singularity, a good angle at the left point
forces its height to be large by the time it reaches the right point (`GoodA.height_ge`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS InteractingSLE IGBlueprint.Lib.ExtBeffara

namespace IGBlueprint.Lib.ExtMillerWu

variable {W : ℝ → ℝ} {z w : ℂ} {T : ℝ}

/-- A function with nonpositive derivative is antitone, on a general interval. -/
theorem antitone_of_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t) (h : ∀ t ∈ Ioo a b, f' t ≤ 0) :
    AntitoneOn f (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => ?_) fun t ht => ?_
  · rw [interior_Icc] at ht ⊢
    exact ((hd t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self).differentiableWithinAt
  · rw [interior_Icc] at ht
    rw [((hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
    exact h t ht

/-- Derivative of the uncentred real part. -/
theorem hasDeriv_re (hW : Continuous W) (hz : z ∈ H) (hT : 0 ≤ T) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => (revMap W s z).re + W s)
      (-(2 * (revMap W r z).re / ‖revMap W r z‖ ^ 2)) (Icc 0 T) r := by
  have h1 := SLE8.hasDerivWithinAt_revFlow hW hz hT hr
  have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt r h1)
  have e : (⇑Complex.reCLM ∘ fun r => SLE8.revFlow W r z) = fun s => (revMap W s z).re + W s := by
    funext q; simp [SLE8.revFlow_def]
  rw [e] at h2
  refine h2.congr_deriv ?_
  rw [← SLE8.revMap_eq_revFlow_sub]
  simp only [Complex.reCLM_apply]
  rw [Complex.div_re, ← Complex.sq_norm]
  simp [neg_div]

/-- The good angle at `z` from time `u` on. -/
structure GoodA (W : ℝ → ℝ) (z : ℂ) (Λ δ u T : ℝ) : Prop where
  hW : Continuous W
  hz : z ∈ H
  hΛ : 0 < Λ
  hδ : 0 < δ
  hδ1 : δ < 1
  hu : 0 ≤ u
  huT : u ≤ T
  ang : ∀ s ∈ Icc u T, ‖revMap W s z‖ ≤ Λ * (revMap W s z).im ^ (1 - δ)

variable {Λ δ u : ℝ}

theorem GoodA.im_mono (h : GoodA W z Λ δ u T) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ T) :
    (revMap W r z).im ≤ (revMap W s z).im := by
  have hd := fun q (hq : q ∈ Icc (0 : ℝ) T) => (hasDeriv_im h.hW h.hz (h.hu.trans h.huT) hq).fun_neg
  have := FwdClock.antitoneOn_Icc_of_hasDerivWithinAt hd (fun q hq => by
    have := im_pos' h.hW h.hz hq.1.le
    have : 0 ≤ 2 * (revMap W q z).im / ‖revMap W q z‖ ^ 2 := by positivity
    linarith) ⟨hr, hrs.trans hs⟩ ⟨hr.trans hrs, hs⟩ hrs
  simp only at this
  linarith

/-- The constant in the growth of the height. -/
def gC (Λ δ : ℝ) : ℝ := (4 - 4 * δ) / Λ ^ 2

theorem gC_pos (hΛ : 0 < Λ) (hδ : δ < 1) : 0 < gC Λ δ := div_pos (by linarith) (by positivity)

/-- **Growth of the height.** -/
theorem GoodA.im_ge (h : GoodA W z Λ δ u T) {s : ℝ} (hs : s ∈ Icc u T) :
    gC Λ δ * (s - u) ≤ (revMap W s z).im ^ (2 - 2 * δ) := by
  have hT : 0 ≤ T := h.hu.trans h.huT
  have hsub : Icc u T ⊆ Icc 0 T := Icc_subset_Icc_left h.hu
  have hd := fun r (hr : r ∈ Icc u T) => ((hasDerivWithinAt_id r (Icc u T)).const_mul (gC Λ δ)).fun_sub
    (((hasDeriv_im h.hW h.hz hT (hsub hr)).mono hsub).rpow_const (p := 2 - 2 * δ)
      (Or.inl (im_pos' h.hW h.hz (h.hu.trans hr.1)).ne'))
  have hanti := antitone_of_deriv hd fun r hr => by
    have hr' : r ∈ Icc u T := Ioo_subset_Icc_self hr
    have hy := im_pos' h.hW h.hz (h.hu.trans hr'.1)
    have hn : 0 < ‖revMap W r z‖ := hy.trans_le (Complex.im_le_norm _)
    have h1 := h.ang r hr'
    set Y := (revMap W r z).im
    have hΛ := h.hΛ
    have h2 : ‖revMap W r z‖ ^ 2 ≤ Λ ^ 2 * Y ^ (2 - 2 * δ) := by
      have h3 : ‖revMap W r z‖ ^ 2 ≤ (Λ * Y ^ (1 - δ)) ^ 2 := by gcongr
      refine h3.trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (Y ^ (1 - δ)) 2, ← Real.rpow_mul hy.le]
      congr 2; push_cast; ring
    have hYp : 0 < Y ^ (2 - 2 * δ) := Real.rpow_pos_of_pos hy _
    have e : 2 * Y / ‖revMap W r z‖ ^ 2 * (2 - 2 * δ) * Y ^ (2 - 2 * δ - 1) =
        2 * (2 - 2 * δ) * Y ^ (2 - 2 * δ) / ‖revMap W r z‖ ^ 2 := by
      rw [Real.rpow_sub_one hy.ne']; field_simp
    rw [e, sub_nonpos, mul_one, gC, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (0 : ℝ) ≤ 2 * (2 - 2 * δ) := by linarith [h.hδ1]
    calc (4 - 4 * δ) * ‖revMap W r z‖ ^ 2 = 2 * (2 - 2 * δ) * ‖revMap W r z‖ ^ 2 := by ring
      _ ≤ 2 * (2 - 2 * δ) * (Λ ^ 2 * Y ^ (2 - 2 * δ)) := mul_le_mul_of_nonneg_left h2 h4
      _ = _ := by ring
  have h0 := hanti ⟨le_rfl, h.huT⟩ hs hs.1
  have h1 : 0 ≤ (revMap W u z).im ^ (2 - 2 * δ) := Real.rpow_nonneg (im_pos' h.hW h.hz h.hu).le _
  simp only [id] at h0
  linarith

/-- The oscillation of the driver after `u` is controlled by the height. -/
theorem GoodA.osc (h : GoodA W z Λ δ u T) {s : ℝ} (hs : s ∈ Icc u T) :
    |W s - W u| ≤ 3 * Λ / (1 - δ) * (revMap W s z).im ^ (1 - δ) := by
  have hT : 0 ≤ T := h.hu.trans h.huT
  have hδ : 0 < 1 - δ := by linarith [h.hδ1]
  have hΛ := h.hΛ
  have hsub : Icc u T ⊆ Icc 0 T := Icc_subset_Icc_left h.hu
  -- both signs at once
  have key : ∀ e : ℝ, |e| = 1 → e * (W s - W u) ≤ 3 * Λ / (1 - δ) * (revMap W s z).im ^ (1 - δ) := by
    intro e he
    have hd := fun r (hr : r ∈ Icc u T) =>
      ((((hasDeriv_re h.hW h.hz hT (hsub hr)).mono hsub).const_mul e).fun_sub
      ((((hasDeriv_im h.hW h.hz hT (hsub hr)).mono hsub).rpow_const (p := 1 - δ)
      (Or.inl (im_pos' h.hW h.hz (h.hu.trans hr.1)).ne')).const_mul (Λ / (1 - δ))))
    have hanti := antitone_of_deriv hd fun r hr => by
      have hr' : r ∈ Icc u T := Ioo_subset_Icc_self hr
      have hy := im_pos' h.hW h.hz (h.hu.trans hr'.1)
      have hn : 0 < ‖revMap W r z‖ := hy.trans_le (Complex.im_le_norm _)
      have h1 := h.ang r hr'
      have h2 := Complex.abs_re_le_norm (revMap W r z)
      set Y := (revMap W r z).im
      set N := ‖revMap W r z‖
      have e1 : Λ / (1 - δ) * (2 * Y / N ^ 2 * (1 - δ) * Y ^ (1 - δ - 1)) =
          2 * (Λ * Y ^ (1 - δ)) / N ^ 2 := by
        rw [Real.rpow_sub_one hy.ne']; field_simp
      have e2 : e * -(2 * (revMap W r z).re / N ^ 2) = 2 * (-(e * (revMap W r z).re)) / N ^ 2 := by
        ring
      rw [e1, e2, sub_nonpos]
      have h3 : -(e * (revMap W r z).re) ≤ N := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, he, one_mul]; exact h2
      gcongr
      exact h3.trans h1
    have h0 := hanti ⟨le_rfl, h.huT⟩ hs hs.1
    have h1 : 0 ≤ Λ / (1 - δ) * (revMap W u z).im ^ (1 - δ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (im_pos' h.hW h.hz h.hu).le _)
    have h2 : -(e * (revMap W s z).re) ≤ Λ * (revMap W s z).im ^ (1 - δ) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, he, one_mul]
      exact (Complex.abs_re_le_norm _).trans (h.ang s hs)
    have h4 : e * (revMap W u z).re ≤ Λ * (revMap W s z).im ^ (1 - δ) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, he, one_mul]
      refine (Complex.abs_re_le_norm _).trans ((h.ang u ⟨le_rfl, h.huT⟩).trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (im_pos' h.hW h.hz h.hu).le
        (h.im_mono h.hu hs.1 hs.2) hδ.le) hΛ.le
    have h3 : Λ * (revMap W s z).im ^ (1 - δ) ≤ Λ / (1 - δ) * (revMap W s z).im ^ (1 - δ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (im_pos' h.hW h.hz (h.hu.trans hs.1)).le _)
      rw [le_div_iff₀ hδ]; nlinarith [h.hδ]
    have e3 : 3 * Λ / (1 - δ) * (revMap W s z).im ^ (1 - δ) =
        Λ / (1 - δ) * (revMap W s z).im ^ (1 - δ) + Λ / (1 - δ) * (revMap W s z).im ^ (1 - δ) +
          Λ / (1 - δ) * (revMap W s z).im ^ (1 - δ) := by
      ring
    rw [e3]
    linarith
  rw [abs_le]
  constructor
  · have := key (-1) (by simp); linarith
  · have := key 1 (by simp); linarith

/-- **A point at horizontal distance `A` at time `u` is reached only at height `≳ A^{1/(1-δ)}`.** -/
theorem GoodA.reach (h : GoodA W z Λ δ u T) (hw : w ∈ H) {s : ℝ} (hs : s ∈ Icc u T) {A C : ℝ}
    (hA : A = (revMap W u w).re) (hC1 : 12 * Λ / (1 - δ) ≤ C) (hC2 : 32 / gC Λ δ ≤ C ^ 2)
    (hAC : C * (revMap W s z).im ^ (1 - δ) ≤ A) : A / 4 ≤ (revMap W s w).re - (revMap W s z).re ∧
    (revMap W s w).re ≤ 2 * A ∧ ld W w s ≤ ld W w u + 1 ∧
    (revMap W s w).im ≤ (revMap W u w).im + A := by
  have hT : 0 ≤ T := h.hu.trans h.huT
  have hδ : 0 < 1 - δ := by linarith [h.hδ1]
  have hΛ := h.hΛ
  have hg := gC_pos h.hΛ h.hδ1
  set m := (revMap W s z).im with hm
  have hm0 : 0 < m := im_pos' h.hW h.hz (h.hu.trans hs.1)
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC1
  have hmp : 0 < m ^ (1 - δ) := Real.rpow_pos_of_pos hm0 _
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hAC
  have hosc : ∀ r ∈ Icc u s, |W r - W u| ≤ A / 4 := fun r hr => by
    have h1 := h.osc (s := r) ⟨hr.1, hr.2.trans hs.2⟩
    have h2 : (revMap W r z).im ^ (1 - δ) ≤ m ^ (1 - δ) :=
      Real.rpow_le_rpow (im_pos' h.hW h.hz (h.hu.trans hr.1)).le
        (h.im_mono (h.hu.trans hr.1) hr.2 hs.2) hδ.le
    have h3 : 3 * Λ / (1 - δ) * m ^ (1 - δ) ≤ C / 4 * m ^ (1 - δ) := by
      refine mul_le_mul_of_nonneg_right ?_ hmp.le
      have : 3 * Λ / (1 - δ) = 12 * Λ / (1 - δ) / 4 := by ring
      rw [this]; linarith
    have h4 : 3 * Λ / (1 - δ) * (revMap W r z).im ^ (1 - δ) ≤ 3 * Λ / (1 - δ) * m ^ (1 - δ) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have htime : 32 * (s - u) ≤ A ^ 2 := by
    have h1 := h.im_ge hs
    have h2 : m ^ (2 - 2 * δ) = (m ^ (1 - δ)) ^ 2 := by
      rw [← Real.rpow_natCast (m ^ (1 - δ)) 2, ← Real.rpow_mul hm0.le]; congr 1; push_cast; ring
    rw [← hm, h2] at h1
    have h3 : (C * m ^ (1 - δ)) ^ 2 ≤ A ^ 2 := by gcongr
    have h4 : 32 ≤ C ^ 2 * gC Λ δ := by rwa [div_le_iff₀ hg] at hC2
    have h5 : 0 ≤ s - u := sub_nonneg.2 hs.1
    calc 32 * (s - u) ≤ C ^ 2 * gC Λ δ * (s - u) := mul_le_mul_of_nonneg_right h4 h5
      _ = C ^ 2 * (gC Λ δ * (s - u)) := by ring
      _ ≤ C ^ 2 * (m ^ (1 - δ)) ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg C)
      _ = (C * m ^ (1 - δ)) ^ 2 := by ring
      _ ≤ A ^ 2 := h3
  -- while the right point stays beyond `A/2` it does not move much
  have hstay : ∀ r ∈ Icc u s, (∀ q ∈ Icc u r, A / 2 ≤ (revMap W q w).re) →
      5 * A / 8 ≤ (revMap W r w).re := by
    intro r hr hq
    have hrT : r ≤ T := hr.2.trans hs.2
    have hr0 : 0 ≤ r := h.hu.trans hr.1
    have hsub : Icc u r ⊆ Icc 0 r := Icc_subset_Icc_left h.hu
    have hd := fun q (hq : q ∈ Icc u r) =>
      ((((hasDeriv_re h.hW hw hr0 (hsub hq)).mono hsub).fun_add
        ((hasDerivWithinAt_id q (Icc u r)).const_mul (4 / A)))).fun_neg
    have hanti := antitone_of_deriv hd fun q hq' => by
      have h1 := hq q (Ioo_subset_Icc_self hq')
      have h2 : ((revMap W q w).re) ^ 2 ≤ ‖revMap W q w‖ ^ 2 := by
        rw [normSq_re_im]; nlinarith [sq_nonneg (revMap W q w).im]
      set X := (revMap W q w).re
      have hX : 0 < X := by linarith
      have h3 : 2 * X / ‖revMap W q w‖ ^ 2 ≤ 4 / A := by
        rw [div_le_div_iff₀ (by nlinarith) hA0]
        nlinarith
      linarith
    have h0 := hanti ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1
    simp only [id, ← hA] at h0
    have h1 := (abs_le.1 (hosc r hr)).2
    have h2 : 4 / A * r - 4 / A * u ≤ A / 8 := by
      have h3 : r - u ≤ s - u := by linarith [hr.2]
      rw [← mul_sub, div_mul_eq_mul_div, div_le_iff₀ hA0]
      nlinarith
    linarith
  have hall : ∀ r ∈ Icc u s, A / 2 ≤ (revMap W r w).re := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr, hrA⟩ := hcon
    have hc : ContinuousOn (fun q => (revMap W q w).re) (Icc u s) :=
      Complex.continuous_re.comp_continuousOn ((continuousOn_revMap_time W h.hW hw
        (h.hu.trans hs.1)).mono (Icc_subset_Icc_left h.hu))
    have hcl : IsClosed (Icc u s ∩ (fun q => (revMap W q w).re) ⁻¹' Iic (A / 2)) :=
      hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set S := Icc u s ∩ (fun q => (revMap W q w).re) ⁻¹' Iic (A / 2) with hS
    have hSne : S.Nonempty := ⟨r, hr, hrA.le⟩
    have hbdd : BddBelow S := ⟨u, fun q hq => hq.1.1⟩
    have hmem := hcl.csInf_mem hSne hbdd
    set r₀ := sInf S
    have h1 := hstay r₀ hmem.1 fun q hq => by
      by_contra hlt
      push Not at hlt
      rcases hq.2.lt_or_eq with h2 | h2
      · exact absurd (csInf_le hbdd ⟨⟨hq.1, hq.2.trans hmem.1.2⟩, hlt.le⟩) (not_le.2 h2)
      · -- at `r₀` the value is exactly `A/2`
        subst h2
        have h3 : u < r₀ := by
          rcases hmem.1.1.lt_or_eq with h4 | h4
          · exact h4
          · rw [← h4, ← hA] at hlt; linarith
        have h4 : ∀ᶠ q in 𝓝[Icc u s] r₀, (revMap W q w).re < A / 2 :=
          (hc r₀ hmem.1).eventually (gt_mem_nhds hlt)
        have h5 : 𝓝[Ioo u r₀] r₀ ≤ 𝓝[Icc u s] r₀ := nhdsWithin_mono _ fun q hq =>
          ⟨hq.1.le, hq.2.le.trans hmem.1.2⟩
        have : (𝓝[Ioo u r₀] r₀).NeBot := right_nhdsWithin_Ioo_neBot h3
        obtain ⟨q, hq1, hq2⟩ := ((h4.filter_mono h5).and self_mem_nhdsWithin).exists
        exact absurd (csInf_le hbdd ⟨⟨hq2.1.le, hq2.2.le.trans hmem.1.2⟩, hq1.le⟩) (not_le.2 hq2.2)
    have h2 : (revMap W r₀ w).re ≤ A / 2 := hmem.2
    linarith
  have h1 := hstay s ⟨hs.1, le_rfl⟩ hall
  have h2 : (revMap W s z).re ≤ A / 8 := by
    have h3 := (Complex.re_le_norm _).trans (h.ang s hs)
    have h4 : Λ ≤ C / 8 := by
      have : Λ ≤ Λ / (1 - δ) := by rw [le_div_iff₀ hδ]; nlinarith [h.hδ]
      have h5 : 12 * Λ / (1 - δ) = 12 * (Λ / (1 - δ)) := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h4 hmp.le]
  have hsub : Icc u s ⊆ Icc 0 s := Icc_subset_Icc_left h.hu
  have hs0 : 0 ≤ s := h.hu.trans hs.1
  have hN : ∀ q ∈ Icc u s, A ^ 2 / 4 ≤ ‖revMap W q w‖ ^ 2 := fun q hq => by
    rw [normSq_re_im]; nlinarith [hall q hq, sq_nonneg (revMap W q w).im]
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have hd := fun q (hq : q ∈ Icc u s) => (hasDeriv_re h.hW hw hs0 (hsub hq)).mono hsub
    have h0 := antitone_of_deriv hd (fun q hq => by
      have h3 := hall q (Ioo_subset_Icc_self hq)
      have : 0 ≤ 2 * (revMap W q w).re / ‖revMap W q w‖ ^ 2 :=
        div_nonneg (by linarith) (sq_nonneg _)
      linarith) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    simp only [← hA] at h0
    have h4 := (abs_le.1 (hosc s ⟨hs.1, le_rfl⟩)).1
    linarith
  · have hd := fun q (hq : q ∈ Icc u s) => ((hasDeriv_ld h.hW hw hs0 (hsub hq)).mono hsub).fun_sub
      ((hasDerivWithinAt_id q (Icc u s)).const_mul (8 / A ^ 2))
    have h0 := antitone_of_deriv hd (fun q hq => by
      have h3 := hN q (Ioo_subset_Icc_self hq)
      have h5 : (2 / (revMap W q w) ^ 2).re ≤ 8 / A ^ 2 := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith
      linarith) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    simp only [id] at h0
    have h4 : 8 / A ^ 2 * s - 8 / A ^ 2 * u ≤ 1 := by
      rw [← mul_sub, div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith [hs.1]
    linarith
  · have hd := fun q (hq : q ∈ Icc u s) => ((hasDeriv_im h.hW hw hs0 (hsub hq)).mono hsub).fun_sub
      ((hasDerivWithinAt_id q (Icc u s)).const_mul (2 / A))
    have h0 := antitone_of_deriv hd (fun q hq => by
      have h3 := hall q (Ioo_subset_Icc_self hq)
      have h6 := im_pos' h.hW hw (h.hu.trans hq.1.le)
      have h7 := hN q (Ioo_subset_Icc_self hq)
      have h5 : 2 * (revMap W q w).im / ‖revMap W q w‖ ^ 2 ≤ 2 / A := by
        rw [div_le_div_iff₀ (by nlinarith) hA0, normSq_re_im]
        nlinarith [sq_nonneg ((revMap W q w).re - (revMap W q w).im), sq_nonneg (revMap W q w).re,
          mul_nonneg h6.le (sub_nonneg.2 h3)]
      linarith) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    simp only [id] at h0
    have h4 : 2 / A * s - 2 / A * u ≤ A := by
      rw [← mul_sub, div_mul_eq_mul_div, div_le_iff₀ hA0]
      nlinarith [hs.1]
    linarith

end IGBlueprint.Lib.ExtMillerWu
