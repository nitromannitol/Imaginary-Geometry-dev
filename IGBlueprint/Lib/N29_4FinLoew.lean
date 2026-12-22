import IGBlueprint.Lib.N29_4FinClock

/-! # Node 29.4: from the imaginary Loewner equation to the hulls -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped NNReal Real Interval

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart
open QuantumZipper (fwdHull fwdMap IsForwardSol)
local notation "QH" => QuantumZipper.H

/-- Map-out functions that agree on an open set have the same hull. -/
theorem hull_eq_of_agree {A B : Set ℂ} {g h : ℂ → ℂ} (hA : IsHPHull A) (hB : IsHPHull B)
    (hg : IsMapOut A g) (hh : IsMapOut B h) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (hUA : U ⊆ QH \ A) (hUB : U ⊆ QH \ B) (he : EqOn g h U) : A = B := by
  set φ := Function.invFunOn g (QH \ A)
  set ψ := Function.invFunOn h (QH \ B)
  have h1 : DifferentiableOn ℂ φ QH := (isConformalBijection_invFunOn hA.isOpen hg.1).1
  have h2 : DifferentiableOn ℂ ψ QH := (isConformalBijection_invFunOn hB.isOpen hh.1).1
  have hHo : IsOpen QH := isOpen_lt continuous_const Complex.continuous_im
  have hHc : IsPreconnected QH := (convex_halfSpace_im_gt 0).isPreconnected
  obtain ⟨u, hu⟩ := hne
  have hgU : IsOpen (g '' U) := by
    have e1 : g '' U = QH ∩ φ ⁻¹' U := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨hg.1.2.mapsTo (hUA hx), ?_⟩
        rw [mem_preimage, show φ (g x) = x from N29_3L.inv_eq hg (hUA hx)]; exact hx
      · rintro ⟨hy, hyU⟩
        exact ⟨φ y, hyU, (N29_3L.inv_mem hg hy).2⟩
    rw [e1]; exact h1.continuousOn.isOpen_inter_preimage hHo hU
  have hag : EqOn φ ψ QH := by
    refine (h1.analyticOnNhd hHo).eqOn_of_preconnected_of_eventuallyEq (h2.analyticOnNhd hHo) hHc
      (hg.1.2.mapsTo (hUA hu)) ?_
    filter_upwards [hgU.mem_nhds (mem_image_of_mem g hu)] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [show φ (g x) = x from N29_3L.inv_eq hg (hUA hx), he hx, show ψ (h x) = x from
      N29_3L.inv_eq hh (hUB hx)]
  have hD : QH \ A = QH \ B := by
    apply Subset.antisymm
    · intro z hz
      have := N29_3L.inv_eq hg hz
      rw [← this, show Function.invFunOn g (QH \ A) (g z) = ψ (g z) from hag (hg.1.2.mapsTo hz)]
      exact (N29_3L.inv_mem hh (hg.1.2.mapsTo hz)).1
    · intro z hz
      have := N29_3L.inv_eq hh hz
      rw [← this, show Function.invFunOn h (QH \ B) (h z) = φ (h z) from (hag (hh.1.2.mapsTo hz)).symm]
      exact (N29_3L.inv_mem hg (hh.1.2.mapsTo hz)).1
  rw [← sdiff_sdiff_cancel_left hA.1, hD, sdiff_sdiff_cancel_left hB.1]

variable {a : HalfPath} {s t T : ℝ≥0} {M : ℝ} {v : ℂ} {W : ℝ≥0 → ℝ}

/-- The driver in the capacity clock, frozen at the capacity at time `T`. -/
def Wc (a : HalfPath) (W : ℝ≥0 → ℝ) (T : ℝ≥0) (u : ℝ) : ℝ :=
  W (inv a (max 0 (min u (a.cap T))).toNNReal)

theorem Wc_cont (ha : a.valid) (hW : Continuous W) (hWf : ∀ s t, a.cap s = a.cap t → W s = W t) :
    Continuous (Wc a W T) :=
  (hat_cont (T := T) ha hWf hW.continuousOn).comp_continuous
    (f := fun u : ℝ => max 0 (min u (a.cap T)))
    (continuous_const.max (continuous_id.min continuous_const)) fun u =>
      ⟨le_max_left _ _, max_le (NNReal.coe_nonneg _) (min_le_right _ _)⟩

theorem Wc_of {u : ℝ} (hu : u ∈ Icc 0 (a.cap T : ℝ)) : Wc a W T u = W (inv a u.toNNReal) := by
  unfold Wc; rw [min_eq_left hu.2, max_eq_right hu.1]

theorem Wc_cap (ha : a.valid) (hWf : ∀ s t, a.cap s = a.cap t → W s = W t) (ht : t ≤ T) :
    Wc a W T (a.cap t) = W t := by
  rw [Wc_of ⟨NNReal.coe_nonneg _, by exact_mod_cast cap_mono ha ht⟩, Real.toNNReal_coe, hat_eq hWf]

theorem Wc_zero (ha : a.valid) (hWf : ∀ s t, a.cap s = a.cap t → W s = W t) (h0 : W 0 = 0) :
    Wc a W T 0 = 0 := by
  have := Wc_cap (W := W) (T := T) ha hWf (zero_le (a := T))
  rwa [cap_zero ha, NNReal.coe_zero, h0] at this

section
variable (ha : a.valid) (hW : Continuous W) (hWf : ∀ s t, a.cap s = a.cap t → W s = W t)
  (hM0 : 1 ≤ M) (hM : ∀ s ≤ T, ‖a.η s‖ ≤ M)
include ha hWf hM0 hM

omit hWf hM0 hM in
theorem exists_time {u : ℝ} (hu : u ∈ Icc 0 (a.cap T : ℝ)) : ∃ r ≤ T, u = a.cap r := by
  obtain ⟨r, hr, hru⟩ := cap_surj ha (u := u.toNNReal) (s := 0) (t := T)
    (by rw [cap_zero ha]; exact zero_le) (Real.toNNReal_le_iff_le_coe.2 hu.2) zero_le
  exact ⟨r, hr.2, by rw [hru, Real.coe_toNNReal _ hu.1]⟩

theorem Bh_le (hv : 50 * M ≤ v.im) {u : ℝ} (hu : u ∈ Icc 0 (a.cap T : ℝ)) :
    ‖Bh a W v u‖ ≤ 1 ∧ ‖Bh a W v u‖ ≤ 4 / v.im := by
  obtain ⟨r, hr, rfl⟩ := exists_time ha hu
  rw [Bh_cap ha hWf, norm_div, Complex.norm_ofNat]
  have h1 := den_low ha hM0 hM hv hr (W r)
  have h2 := im_far ha (by linarith : 0 < M) (fun s hs => hM s (hs.trans hr)) (z := v) (by linarith)
  have h3 := im_le_norm_sub (y := Gf a r v) (W r)
  have hv0 : 0 < v.im := by linarith
  refine ⟨by rw [div_le_one (by linarith)]; linarith, ?_⟩
  rw [div_le_div_iff₀ (by linarith) hv0]
  linarith

theorem Bh_diff {u : ℝ} (hu : u ∈ Icc 0 (a.cap T : ℝ)) :
    DifferentiableOn ℂ (fun v => Bh a W v u) {v | 50 * M < v.im} := by
  obtain ⟨r, hr, rfl⟩ := exists_time ha hu
  simp only [Bh_cap ha hWf]
  have hsub : {v : ℂ | 50 * M < v.im} ⊆ QH \ Kf a r := fun v hv =>
    mem_ext (by linarith) (fun s hs => hM s (hs.trans hr)) (by have : 50 * M < v.im := hv; linarith)
      (by have : 50 * M < v.im := hv; linarith [im_le_norm (z := v)])
  refine (differentiableOn_const _).div (((mapOut ha r).1.1.mono hsub).sub_const _) fun v hv h0 => ?_
  have h1 := den_low ha hM0 hM (le_of_lt hv) hr (W r)
  rw [h0, norm_zero] at h1; linarith

include hW in
/-- The integral of the field is holomorphic in the high point. -/
theorem Ih_diff (ht : t ≤ T) : DifferentiableOn ℂ (fun v => Ih a W v t) {v | 50 * M < v.im} := by
  intro v₀ hv₀
  have hop : IsOpen {v : ℂ | 50 * M < v.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hop v₀ hv₀
  have hct : (a.cap t : ℝ) ≤ a.cap T := by exact_mod_cast cap_mono ha ht
  have hsub : ∀ u ∈ Ι (0 : ℝ) (a.cap t), u ∈ Icc 0 (a.cap T : ℝ) := fun u hu => by
    rw [uIoc_of_le (NNReal.coe_nonneg _)] at hu
    exact ⟨hu.1.le, hu.2.trans hct⟩
  have hmeas : ∀ v : ℂ, 50 * M < v.im →
      AEStronglyMeasurable (Bh a W v) (volume.restrict (Ι (0 : ℝ) (a.cap t))) := fun v hv =>
    ((Bh_cont ha hW hWf hM0 hM (le_of_lt hv)).mono hsub).aestronglyMeasurable measurableSet_uIoc
  have hda : ∀ u ∈ Ι (0 : ℝ) (a.cap t), ∀ v : ℂ, 50 * M < v.im →
      HasDerivAt (fun v => Bh a W v u) (deriv (fun v => Bh a W v u) v) v := fun u hu v hv =>
    ((Bh_diff ha hWf hM0 hM (hsub u hu)).differentiableAt (hop.mem_nhds hv)).hasDerivAt
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := (0 : ℝ)) (b := (a.cap t : ℝ))
    (F := fun v u => Bh a W v u) (F' := fun v u => deriv (fun v => Bh a W v u) v) (x₀ := v₀)
    (s := ball v₀ (r / 2)) (bound := fun _ => 1 / (r / 4)) (ball_mem_nhds _ (by positivity))
    (Filter.mem_of_superset (hop.mem_nhds hv₀) fun v hv => hmeas v hv) ?_ ?_ ?_ (by simp) ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · have h0 : ((a.cap 0 : ℝ≥0) : ℝ) = 0 := by rw [cap_zero ha]; rfl
    have := Bh_int (v := v₀) ha hW hWf hM0 hM (le_of_lt hv₀) (zero_le (a := t)) ht
    rwa [h0] at this
  · -- the derivative is a limit of difference quotients
    set h : ℕ → ℂ := fun n => ((r / 2 / ((n : ℝ) + 1) : ℝ) : ℂ) with hh
    have hhp : ∀ n : ℕ, 0 < r / 2 / ((n : ℝ) + 1) := fun n => div_pos (half_pos hr) (by positivity)
    have hmem : ∀ n, 50 * M < (v₀ + h n).im := fun n => by
      refine hball ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hh]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hhp n)]
      calc r / 2 / ((n : ℝ) + 1) ≤ r / 2 := div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        _ < r := by linarith
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n u => (h n)⁻¹ • (Bh a W (v₀ + h n) u - Bh a W v₀ u))
      (fun n => AEStronglyMeasurable.const_smul (f := fun u => Bh a W (v₀ + h n) u - Bh a W v₀ u)
        ((hmeas _ (hmem n)).sub (hmeas _ hv₀)) (h n)⁻¹) ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun u hu => ?_)
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 (hda u hu v₀ hv₀))
    refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
    · have h2 : Tendsto (fun n : ℕ => r / 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 2)
        simpa [mul_one_div, div_eq_mul_inv] using this
      have h3 := (Complex.continuous_ofReal.tendsto 0).comp h2
      rw [Complex.ofReal_zero] at h3
      exact h3
    · simp only [hh, mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
      exact (hhp n).ne'
  · refine ae_of_all _ fun u hu v hv => ?_
    have hcb : closedBall v (r / 4) ⊆ {v : ℂ | 50 * M < v.im} := fun z hz => hball (by
      rw [mem_ball] at hv ⊢; rw [mem_closedBall] at hz
      linarith [dist_triangle z v v₀])
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (R := r / 4) (C := 1) (by positivity)
      (((Bh_diff ha hWf hM0 hM (hsub u hu)).mono hcb).diffContOnCl_ball
        (Subset.refl _)) fun z hz => ?_)
    exact (Bh_le ha hWf hM0 hM (le_of_lt (hcb (sphere_subset_closedBall hz))) (hsub u hu)).1
  · exact ae_of_all _ fun u hu v hv => hda u hu v (hball (ball_subset_ball (by linarith) hv))

/-! ### The Loewner equation -/

/-- The imaginary equation on a dense set gives the full equation. -/
theorem full_eq (hW : Continuous W) {D : Set ℂ} (hD : Dense D)
    (him : ∀ v ∈ D, 200 * M ≤ v.im → ∀ t ≤ T, (Gf a t v).im = v.im + (Ih a W v t).im)
    (ht : t ≤ T) (hv : 200 * M < v.im) : Gf a t v = v + Ih a W v t := by
  set U : Set ℂ := {v | 200 * M < v.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsConnected U := ⟨⟨v, hv⟩, (convex_halfSpace_im_gt (200 * M)).isPreconnected⟩
  have hU50 : U ⊆ {v | 50 * M < v.im} := fun v hv => by
    have : 200 * M < v.im := hv
    show 50 * M < v.im; linarith
  have hMt := fun s hs => hM s (le_trans hs ht)
  have hsub : U ⊆ QH \ Kf a t := fun v hv => by
    have : 200 * M < v.im := hv
    exact mem_ext (by linarith) hMt (by linarith) (by linarith [im_le_norm (z := v)])
  set f : ℂ → ℂ := fun v => Gf a t v - v - Ih a W v t with hf
  have hfd : DifferentiableOn ℂ f U := (((mapOut ha t).1.1.mono hsub).sub differentiableOn_id).sub
    ((Ih_diff ha hW hWf hM0 hM ht).mono hU50)
  have hf0 : ∀ v ∈ U, (f v).im = 0 := by
    have hc : ContinuousOn (fun v => (f v).im) U := Complex.continuous_im.comp_continuousOn hfd.continuousOn
    have h1 : ∀ v ∈ U ∩ D, (f v).im = 0 := fun v hv => by
      have := him v hv.2 (le_of_lt hv.1) t ht
      simp only [hf, Complex.sub_im]; linarith
    intro v hv
    have hcl : v ∈ closure (U ∩ D) := hD.open_subset_closure_inter hUo hv
    have h2 : (f v).im ∈ closure ((fun v => (f v).im) '' (U ∩ D)) :=
      ((hc v hv).mono inter_subset_left).mem_closure_image hcl
    have h3 : (fun v => (f v).im) '' (U ∩ D) ⊆ {0} := by rintro _ ⟨x, hx, rfl⟩; exact h1 x hx
    exact (closure_minimal h3 isClosed_singleton) h2
  obtain ⟨c, hc⟩ := (hfd.analyticOnNhd hUo).eq_const_of_im_eq_const hf0 hUo hUc
  -- the constant vanishes at infinity
  have hc0 : c = 0 := by
    have hκ := two_cap_le ha (by linarith : 0 < M) hMt
    have hκ0 : (0 : ℝ) ≤ a.cap t := NNReal.coe_nonneg _
    have hbd : ∀ k : ℕ, 200 * M < k → ‖c‖ ≤ (64 * M ^ 2 + 4 * a.cap t) / k := by
      intro k hk
      have hk0 : (0 : ℝ) < k := by linarith
      have hmem : ((k : ℝ) : ℂ) * Complex.I ∈ U := by
        show 200 * M < _; simpa using hk
      have h1 := far_I ha hM0 hMt (k := k) (by linarith)
      have h2 : ‖Ih a W (((k : ℝ) : ℂ) * Complex.I) t‖ ≤ 4 * a.cap t / k := by
        have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := a.cap t)
          (f := Bh a W (((k : ℝ) : ℂ) * Complex.I)) (C := 4 / k) fun u hu => by
            rw [uIoc_of_le hκ0] at hu
            have := (Bh_le ha hWf hM0 hM (v := ((k : ℝ) : ℂ) * Complex.I) (by simp; linarith)
              (u := u) ⟨hu.1.le, hu.2.trans (by exact_mod_cast cap_mono ha ht)⟩).2
            simpa using this
        rw [sub_zero, abs_of_nonneg hκ0] at h3
        refine h3.trans (le_of_eq ?_); ring
      rw [← hc _ hmem, add_div]
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hlim : Tendsto (fun k : ℕ => (64 * M ^ 2 + 4 * (a.cap t : ℝ)) / k) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have : ‖c‖ ≤ 0 := ge_of_tendsto hlim
      ((tendsto_natCast_atTop_atTop.eventually_gt_atTop (200 * M)).mono fun k hk => hbd k hk)
    exact norm_le_zero_iff.1 this
  have := hc v hv
  rw [hc0] at this
  simp only [hf] at this
  linear_combination this

/-- **The hulls are Loewner hulls** of the driver in the capacity clock. -/
theorem loewner (hW : Continuous W) (h0 : W 0 = 0) {D : Set ℂ} (hD : Dense D)
    (him : ∀ v ∈ D, 200 * M ≤ v.im → ∀ t ≤ T, (Gf a t v).im = v.im + (Ih a W v t).im)
    (ht : t ≤ T) : Kf a t = fwdHull (Wc a W T) (a.cap t) ∧
      EqOn (Gf a t) (fun z => fwdMap (Wc a W T) (a.cap t) z + Wc a W T (a.cap t)) (QH \ Kf a t) := by
  have hWc := Wc_cont (T := T) ha hW hWf
  have hWc0 := Wc_zero (T := T) ha hWf h0
  have hκ0 : (0 : ℝ) ≤ a.cap t := NNReal.coe_nonneg _
  have hκT : (a.cap t : ℝ) ≤ a.cap T := by exact_mod_cast cap_mono ha ht
  have hsol : ∀ v : ℂ, 200 * M < v.im → IsForwardSol (Wc a W T) v (a.cap t)
      (fun u => Gf a (inv a u.toNNReal) v - W (inv a u.toNNReal)) := by
    intro v hv
    have hcont : ContinuousOn (fun u : ℝ => Gf a (inv a u.toNNReal) v - (W (inv a u.toNNReal) : ℂ))
        (Icc 0 (a.cap T : ℝ)) :=
      hat_cont ha (f := fun s => Gf a s v - W s) (fun s t h => by simp only [Gf_flat ha v s t h, hWf s t h])
        ((Gf_cont ha hM0 hM (by linarith)).sub (Complex.continuous_ofReal.comp hW).continuousOn)
    refine ⟨hcont.mono (Icc_subset_Icc_right hκT), fun u hu => ?_⟩
    have hu' : u ∈ Icc 0 (a.cap T : ℝ) := ⟨hu.1, hu.2.trans hκT⟩
    obtain ⟨r, hr, hru⟩ := exists_time ha hu'
    have e1 : Gf a (inv a u.toNNReal) v = Gf a r v := by
      rw [hru, Real.toNNReal_coe]; exact hat_eq (f := fun s => Gf a s v) (fun s t h => Gf_flat ha v s t h) r
    have e2 : W (inv a u.toNNReal) = W r := by rw [hru, Real.toNNReal_coe]; exact hat_eq hWf r
    constructor
    · show Gf a (inv a u.toNNReal) v - (W (inv a u.toNNReal) : ℂ) ≠ 0
      rw [e1, e2]
      intro h
      have := den_low ha hM0 hM (v := v) (by linarith) hr (W r)
      rw [h, norm_zero] at this; linarith
    · have h1 := full_eq ha hWf hM0 hM hW hD him hr hv
      have h2 : Wc a W T u = W r := by rw [Wc_of hu', e2]
      show Gf a (inv a u.toNNReal) v - (W (inv a u.toNNReal) : ℂ) =
        v - (Wc a W T u : ℂ) + ∫ s in (0 : ℝ)..u, Bh a W v s
      rw [e1, e2, h2, h1, hru]
      unfold Ih; ring
  have hB : IsHPHull (fwdHull (Wc a W T) (a.cap t)) := isHPHull_fwdHull hWc hκ0
  have hmapB := isMapOut_fwdMap hWc hWc0 hκ0
  set U : Set ℂ := {v | 200 * M < v.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUA : U ⊆ QH \ Kf a t := fun v hv => by
    have : 200 * M < v.im := hv
    exact mem_ext (by linarith) (fun s hs => hM s (le_trans hs ht)) (by linarith)
      (by linarith [im_le_norm (z := v)])
  have hUB : U ⊆ QH \ fwdHull (Wc a W T) (a.cap t) := fun v hv =>
    ⟨(hUA hv).1, (YuanCorollary13.not_mem_fwdHull_iff hWc hκ0 (hUA hv).1).2 ⟨_, hsol v hv⟩⟩
  have hagree : EqOn (Gf a t) (fun z => fwdMap (Wc a W T) (a.cap t) z + Wc a W T (a.cap t)) U := by
    intro v hv
    have h1 := QuantumZipper.fwdMap_eq hWc (hUA hv).1 (hsol v hv) (right_mem_Icc.2 hκ0)
    show _ = fwdMap (Wc a W T) (a.cap t) v + Wc a W T (a.cap t)
    rw [h1, Wc_cap ha hWf ht, Real.toNNReal_coe,
      hat_eq (f := fun s => Gf a s v) (fun s t h => Gf_flat ha v s t h) t, hat_eq hWf t]
    ring
  have hne : U.Nonempty := ⟨((200 * M + 1 : ℝ) : ℂ) * Complex.I, by
    show 200 * M < _; simp⟩
  have hEq := hull_eq_of_agree (hull ha t) hB (mapOut ha t) hmapB hUo hne hUA hUB hagree
  refine ⟨hEq, ?_⟩
  have h2 := mapOut ha t
  exact h2.eqOn (hull ha t) (by rw [hEq]; exact hmapB)

end

end IGBlueprint.Lib.N29_4Fin
