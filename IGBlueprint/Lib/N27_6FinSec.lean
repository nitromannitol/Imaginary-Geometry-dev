import IGBlueprint.Lib.N27_6FinSid

/-!
# Node 27.6: the conformal corner between an arc and the wall

`corner`: an arc of the half-plane which ends at the point `x` of the wall, continued by the wall on one side of `x`, has a
chart on a half-disk whose values lie in the half-plane near `x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N27_1Fin

theorem mem_clHalf {r : ℝ} {z : ℂ} (h1 : 0 ≤ z.im) (h2 : ‖z‖ < r) : z ∈ closure (halfDisk r) := by
  rw [halfDisk, inter_comm]
  refine isOpen_ball.inter_closure ⟨mem_ball_zero_iff.2 h2, ?_⟩
  have h3 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  rw [h3]; exact h1

theorem clHalf_sub {r : ℝ} {z : ℂ} (hz : z ∈ closure (halfDisk r)) : 0 ≤ z.im ∧ ‖z‖ ≤ r := by
  have h3 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  refine ⟨?_, ?_⟩
  · have := closure_mono inter_subset_left hz
    rw [h3] at this; exact this
  · exact mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall (closure_mono inter_subset_right hz))

theorem sgn_sq (e : Side) : e.sign * e.sign = 1 := by cases e <;> norm_num [Side.sign]
theorem sgn_abs (e : Side) : |e.sign| = 1 := by cases e <;> norm_num [Side.sign]

/-- **The corner.** -/
theorem corner {p : ℝ → ℂ} {d x : ℝ} (e : Side) (hd : 0 < d) (hc : ContinuousOn p (Icc (-d) d))
    (hi : InjOn p (Icc (-d) d)) (hw : ∀ u ∈ Icc (-d) d, e.sign * u ≤ 0 → p u = ((x + u : ℝ) : ℂ))
    (hpH : ∀ u ∈ Icc (-d) d, 0 < e.sign * u → p u ∈ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (φ : ℂ → ℂ) (g : ℝ → ℝ), 0 < r ∧ ContinuousOn φ (closure (halfDisk r)) ∧
      InjOn φ (closure (halfDisk r)) ∧ DifferentiableOn ℂ φ (halfDisk r) ∧ Continuous g ∧ g 0 = 0 ∧
      StrictMonoOn g (Icc (-r) r) ∧ (∀ t : ℝ, φ t = p (g t)) ∧ (∀ t ∈ Icc (-r) r, g t ∈ Icc (-d) d) ∧
      (∀ z ∈ closure (halfDisk r), φ z ∈ ball (x : ℂ) ε) ∧ MapsTo φ (halfDisk r) H := by
  set s := e.sign with hs
  have hss : s * s = 1 := sgn_sq e
  have hsa : |s| = 1 := sgn_abs e
  obtain ⟨r₁, φ, g, hr₁, hφc, hφi, hφd, hg, hg0, hgm, hφ⟩ := N27_2.chart hd hc hi
  obtain ⟨r₀, hr₀, hgd⟩ : ∃ r₀ > 0, ∀ t : ℝ, |t| < r₀ → g t ∈ Icc (-d) d := by
    have h1 := hg.tendsto 0
    rw [hg0] at h1
    obtain ⟨r₀, h2, h3⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (Icc_mem_nhds (by linarith : -d < 0) hd))
    exact ⟨r₀, h2, fun t ht => h3 (by rw [Real.dist_eq, sub_zero]; exact ht)⟩
  set r₂ := min (r₀ / 2) (r₁ / 2) with hr₂
  have hr₂0 : 0 < r₂ := lt_min (by linarith) (by linarith)
  have hr₂1 : r₂ < r₁ := (min_le_right _ _).trans_lt (by linarith)
  have hgd' : ∀ t : ℝ, |t| ≤ r₂ → g t ∈ Icc (-d) d := fun t ht =>
    hgd t (ht.trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  have hIcc : ∀ t : ℝ, |t| ≤ r₂ → t ∈ Icc (-r₁) r₁ := fun t ht =>
    ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
  have h0m : (0 : ℝ) ∈ Icc (-r₁) r₁ := ⟨by linarith, hr₁.le⟩
  -- signs of the boundary values
  have hsg : ∀ t : ℝ, |t| ≤ r₂ → 0 < s * t → 0 < s * g t := fun t ht h => by
    cases e
    · simp only [Side.sign, neg_one_mul, neg_pos] at hs h ⊢
      rw [hs] at h ⊢
      have := hgm (hIcc t ht) h0m (by linarith); rw [hg0] at this; linarith
    · simp only [Side.sign, one_mul] at hs h ⊢
      rw [hs] at h ⊢
      have := hgm h0m (hIcc t ht) (by linarith); rw [hg0] at this; linarith
  have hsg' : ∀ t : ℝ, |t| ≤ r₂ → s * t < 0 → s * g t < 0 := fun t ht h => by
    cases e
    · simp only [Side.sign] at hs
      rw [hs] at h ⊢
      have := hgm h0m (hIcc t ht) (by linarith); rw [hg0] at this; linarith
    · simp only [Side.sign] at hs
      rw [hs] at h ⊢
      have := hgm (hIcc t ht) h0m (by linarith); rw [hg0] at this; linarith
  have hp0 : p 0 = x := by have := hw 0 ⟨by linarith, hd.le⟩ (by simp); simpa using this
  have hφ0 : φ 0 = x := by have := hφ 0; rw [hg0, hp0] at this; simpa using this
  have habs : ∀ t : ℝ, |s * t| = |t| := fun t => by rw [abs_mul, hsa, one_mul]
  have hmul : ∀ t : ℝ, s * (s * t) = t := fun t => by rw [← mul_assoc, hss, one_mul]
  -- the comparison radius
  have hr₂a : |s * r₂| ≤ r₂ := by rw [habs, abs_of_pos hr₂0]
  have hr₂b : |s * -r₂| ≤ r₂ := by rw [habs, abs_neg, abs_of_pos hr₂0]
  have hcH : p (g (s * r₂)) ∈ H := hpH _ (hgd' _ hr₂a) (hsg _ hr₂a (by rw [hmul]; exact hr₂0))
  have hneg := hsg' _ hr₂b (by rw [hmul]; linarith)
  set ρ₀ := min ‖p (g (s * r₂)) - x‖ (min (-(s * g (s * -r₂))) ε) with hρ₀
  have hρ₀0 : 0 < ρ₀ := by
    refine lt_min (norm_pos_iff.2 fun h => ?_) (lt_min (by linarith) hε)
    rw [sub_eq_zero.1 h] at hcH
    exact absurd (show 0 < ((x : ℂ)).im from hcH) (by simp)
  obtain ⟨r₃, hr₃, hnear⟩ : ∃ r₃ > 0, ∀ z ∈ closure (halfDisk r₁), ‖z‖ < r₃ → φ z ∈ ball (x : ℂ) ρ₀ := by
    have h1 := (hφc 0 (mem_clHalf (by simp) (by simpa using hr₁))).tendsto
    rw [hφ0] at h1
    obtain ⟨r₃, h2, h3⟩ := Metric.mem_nhdsWithin_iff.1 (h1 (ball_mem_nhds _ hρ₀0))
    exact ⟨r₃, h2, fun z hz hzr => h3 ⟨mem_ball_zero_iff.2 hzr, hz⟩⟩
  set r := min (r₂ / 2) (r₃ / 2) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hrr₂ : r < r₂ := (min_le_left _ _).trans_lt (by linarith)
  have hrr₃ : r < r₃ := (min_le_right _ _).trans_lt (by linarith)
  have hsub : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ r → z ∈ closure (halfDisk r₁) ∧ φ z ∈ ball (x : ℂ) ρ₀ := fun z h1 h2 => by
    have h3 := mem_clHalf (r := r₁) h1 (by linarith)
    exact ⟨h3, hnear z h3 (by linarith)⟩
  have hopen : ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ r → z ∈ halfDisk r₁ := fun z h1 h2 => ⟨h1, mem_ball_zero_iff.2 (by linarith)⟩
  -- no value on the wall
  have hoffw : ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ r → ∀ u : ℝ, φ z = ((x + u : ℝ) : ℂ) → 0 < s * u := fun z h1 h2 u hu => by
    by_contra h3
    have h3 := not_lt.1 h3
    obtain ⟨h4, h5⟩ := hsub z h1.le h2
    have h6 : |u| < -(s * g (s * -r₂)) := by
      rw [mem_ball, dist_eq_norm, hu, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, add_sub_cancel_left] at h5
      exact h5.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h7 : ContinuousOn (fun t : ℝ => s * g (s * t)) (Icc (-r₂) 0) := by fun_prop
    have h8 : s * g (s * -r₂) ≤ s * u := by
      have := neg_abs_le (s * u); rw [habs] at this; linarith
    obtain ⟨t, ht, h9⟩ := intermediate_value_Icc (by linarith) h7 ⟨h8, by simp only [mul_zero, hg0]; exact h3⟩
    have h9 : s * g (s * t) = s * u := h9
    have h10 : g (s * t) = u := by have := congrArg (s * ·) h9; simpa only [hmul] using this
    have ht' : |s * t| ≤ r₂ := by rw [habs, abs_le]; exact ⟨ht.1, ht.2.trans hr₂0.le⟩
    have h11 : φ ((s * t : ℝ) : ℂ) = φ z := by
      rw [hφ, h10, hu]; exact hw u (h10 ▸ hgd' _ ht') h3
    have h12 := hφi (mem_clHalf (by simp) (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)) h4 h11
    rw [← h12] at h1; simp at h1
  -- the base point on the wall
  set y₀ : ℝ := s * -(r / 2) with hy₀
  have hy₀a : |y₀| = r / 2 := by rw [hy₀, habs, abs_neg, abs_of_pos (by linarith)]
  have hy₀r : |y₀| ≤ r₂ := by linarith
  have hy₀n : ‖(y₀ : ℂ)‖ = r / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, hy₀a]
  have hy₀s : s * g y₀ < 0 := hsg' _ hy₀r (by rw [hy₀, hmul]; linarith)
  have hφy : φ y₀ = ((x + g y₀ : ℝ) : ℂ) := by rw [hφ]; exact hw _ (hgd' _ hy₀r) hy₀s.le
  obtain ⟨ρ₁, hρ₁, hnear₁⟩ : ∃ ρ₁ > 0, ∀ z ∈ closure (halfDisk r₁), ‖z - y₀‖ < ρ₁ → ‖φ z - φ y₀‖ < -(s * g y₀) := by
    have h1 := (hφc y₀ (mem_clHalf (by simp) (by rw [hy₀n]; linarith))).tendsto
    obtain ⟨ρ₁, h2, h3⟩ := Metric.mem_nhdsWithin_iff.1 (h1 (ball_mem_nhds _ (show 0 < -(s * g y₀) by linarith)))
    exact ⟨ρ₁, h2, fun z hz hzr => by
      have := h3 ⟨mem_ball_iff_norm.2 hzr, hz⟩
      exact mem_ball_iff_norm.1 this⟩
  set ρ := min ρ₁ (r / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ (by linarith)
  have hbr : ∀ z ∈ ball (y₀ : ℂ) ρ, ‖z‖ ≤ r ∧ ‖z - y₀‖ < ρ₁ := fun z hz => by
    have h1 := mem_ball_iff_norm.1 hz
    have h2 := norm_add_le (z - y₀) y₀
    rw [sub_add_cancel, hy₀n] at h2
    exact ⟨by linarith [min_le_right ρ₁ (r / 2)], h1.trans_le (min_le_left _ _)⟩
  have hup : ∀ z ∈ H ∩ ball (y₀ : ℂ) ρ, 0 < (φ z).im := by
    refine up_side (f := fun t => x + g t) hρ0 (hφc.mono fun z hz => (hsub z hz.1 (hbr z hz.2).1).1)
      (hφd.mono fun z hz => hopen z hz.1 (hbr z hz.2).1)
      (hφi.mono fun z hz => (hsub z (le_of_lt (show 0 < z.im from hz.1)) (hbr z hz.2).1).1) (fun z hz h0 => ?_)
      (fun t ht => ?_) fun t ht t' ht' htt => ?_
    · have h1 : 0 < z.im := hz.1
      obtain ⟨h2, h3⟩ := hbr z hz.2
      have h4 : φ z = ((x + ((φ z).re - x) : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0])
      have h5 := hoffw z h1 h2 _ h4
      have h6 := hnear₁ z (hsub z h1.le h2).1 h3
      rw [h4, hφy, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← habs] at h6
      have h7 := le_abs_self (s * (x + ((φ z).re - x) - (x + g y₀)))
      have h8 : s * (x + ((φ z).re - x) - (x + g y₀)) = s * ((φ z).re - x) - s * g y₀ := by ring
      linarith
    · obtain ⟨h2, h3⟩ := hbr _ ht
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      rw [hφ]
      refine hw _ (hgd' _ (by linarith)) ?_
      by_contra h4
      have h4 := not_le.1 h4
      have h5 : 0 < s * t := by
        by_contra h6
        rcases (not_lt.1 h6).lt_or_eq with h7 | h7
        · linarith [hsg' t (by linarith) h7]
        · have : t = 0 := by have := congrArg (s * ·) h7; simpa only [hmul, mul_zero] using this
          rw [this, hg0, mul_zero] at h4; exact lt_irrefl _ h4
      have h6 : ‖((t : ℝ) : ℂ) - y₀‖ < r / 2 := (mem_ball_iff_norm.1 ht).trans_le (min_le_right _ _)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← habs] at h6
      have h7 := le_abs_self (s * (t - y₀))
      have h8 : s * (t - y₀) = s * t + r / 2 := by rw [mul_sub, hy₀, hmul]; ring
      linarith
    · have h1 : ∀ t : ℝ, (t : ℂ) ∈ ball (y₀ : ℂ) ρ → t ∈ Icc (-r₁) r₁ := fun t ht => by
        have := (hbr _ ht).1
        rw [Complex.norm_real, Real.norm_eq_abs] at this
        exact hIcc t (by linarith)
      show x + g t < x + g t'
      linarith [hgm (h1 t ht) (h1 t' ht') htt]
  have hwp := fun z hz => hsub z (clHalf_sub (r := r) hz).1 (clHalf_sub hz).2
  have hcl : closure (halfDisk r) ⊆ closure (halfDisk r₁) := fun z hz => (hwp z hz).1
  refine ⟨r, φ, g, hr0, hφc.mono hcl, hφi.mono hcl, hφd.mono fun z hz => hopen z hz.1 (mem_ball_zero_iff.1 hz.2).le,
    hg, hg0, hgm.mono (Icc_subset_Icc (by linarith) (by linarith)), hφ,
    fun t ht => hgd' t (by rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩),
    fun z hz => ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) (hwp z hz).2, fun w hwr => ?_⟩
  -- a path from the wall to a bad point crosses the wall again
  have hwi : 0 < w.im := hwr.1
  have hwn : ‖w‖ < r := mem_ball_zero_iff.1 hwr.2
  by_contra hbad
  have hbad : (φ w).im ≤ 0 := not_lt.1 hbad
  let q : ℝ → ℂ := fun t => y₀ + t * (w - y₀)
  have hqi : ∀ t : ℝ, (q t).im = t * w.im := fun t => by simp [q]
  have hqn : ∀ t ∈ Icc (0 : ℝ) 1, ‖q t‖ ≤ r := fun t ht => by
    have h1 : q t = ((1 - t : ℝ) : ℂ) * y₀ + (t : ℂ) * w := by simp only [q]; push_cast; ring
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hy₀n, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2]),
      Real.norm_of_nonneg ht.1]
    nlinarith [ht.1, ht.2]
  have hqm : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ closure (halfDisk r₁) ∧ φ (q t) ∈ ball (x : ℂ) ρ₀ := fun t ht =>
    hsub _ (by rw [hqi]; exact mul_nonneg ht.1 hwi.le) (hqn t ht)
  have hq0 : q 0 = y₀ := by simp [q]
  have hq1 : q 1 = w := by simp [q]
  have hFc : ContinuousOn (fun t => φ (q t)) (Icc 0 1) := hφc.comp (by fun_prop) fun t ht => (hqm t ht).1
  have hFi : ContinuousOn (fun t => (φ (q t)).im) (Icc 0 1) := Complex.continuous_im.comp_continuousOn hFc
  obtain ⟨η, hη, hη'⟩ : ∃ η > 0, ∀ t, 0 < t → t < η → 0 < (φ (q t)).im := by
    have h1 : Continuous q := by fun_prop
    have h2 := (h1.tendsto 0).eventually (by rw [hq0]; exact ball_mem_nhds _ hρ0)
    obtain ⟨η, h3, h4⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨η, h3, fun t ht0 ht => hup _ ⟨by show 0 < (q t).im; rw [hqi]; exact mul_pos ht0 hwi,
      h4 (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht)⟩⟩
  have hη1 : η ≤ 1 := by
    by_contra h1
    have := hη' 1 one_pos (not_le.1 h1)
    rw [hq1] at this; linarith
  set B : Set ℝ := Icc η 1 ∩ (fun t => (φ (q t)).im) ⁻¹' Iic 0 with hB
  have hBc : IsCompact B := isCompact_Icc.of_isClosed_subset
    ((hFi.mono (Icc_subset_Icc hη.le le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t₁, ht₁, hmin⟩ := hBc.exists_isLeast ⟨1, ⟨hη1, le_rfl⟩, by show (φ (q 1)).im ≤ 0; rw [hq1]; exact hbad⟩
  have ht₁0 : 0 < t₁ := hη.trans_le ht₁.1.1
  have hpos : ∀ t ∈ Ioo 0 t₁, 0 < (φ (q t)).im := fun t ht => by
    by_contra h1
    have h2 : η ≤ t := by
      by_contra h3; exact h1 (hη' t ht.1 (not_le.1 h3))
    exact absurd (hmin ⟨⟨h2, ht.2.le.trans ht₁.1.2⟩, not_lt.1 h1⟩) (not_le.2 ht.2)
  have hzero : (φ (q t₁)).im = 0 := by
    refine le_antisymm ht₁.2 ?_
    have h1 : ContinuousWithinAt (fun t => (φ (q t)).im) (Ioo 0 t₁) t₁ :=
      (hFi t₁ ⟨ht₁0.le, ht₁.1.2⟩).mono fun t ht => ⟨ht.1.le, ht.2.le.trans ht₁.1.2⟩
    have hne : (𝓝[Ioo 0 t₁] t₁).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht₁0.ne]; exact ⟨ht₁0.le, le_rfl⟩
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hpos t ht).le
  have hr1 : φ (q t₁) = ((x + ((φ (q t₁)).re - x) : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hzero])
  have hside := hoffw _ (by rw [hqi]; exact mul_pos ht₁0 hwi) (hqn t₁ ⟨ht₁0.le, ht₁.1.2⟩) _ hr1
  have hsc : ∀ t ∈ Icc (0 : ℝ) 1, t₁ * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg ht₁0.le ht.1, mul_le_one₀ ht₁.1.2 ht.1 ht.2⟩
  have hTn : ∀ t ∈ Ioc 0 r₂, |s * t| ≤ r₂ := fun t ht => by rw [habs, abs_of_pos ht.1]; exact ht.2
  refine no_cross (σ := fun t => φ (q (t₁ * t))) (a := x + g y₀) (b := x + ((φ (q t₁)).re - x)) (x := x) (ρ := ρ₀)
    (T := (fun t : ℝ => p (g (s * t))) '' Ioc 0 r₂) (c := p (g (s * r₂)))
    (hFc.comp (by fun_prop) hsc) (fun t ht u hu h => ?_) (by simp only [mul_zero, hq0]; exact hφy) (by simp only [mul_one]; exact hr1)
    (fun t ht => hpos _ ⟨mul_pos ht₁0 ht.1, by nlinarith [ht.2]⟩) (fun t ht => (hqm _ (hsc t ht)).2) ?_ ?_ ?_ ?_
    ⟨r₂, ⟨hr₂0, le_rfl⟩, rfl⟩ (min_le_left _ _) ?_
  · have h1 := congrArg Complex.im (hφi (hqm _ (hsc t ht)).1 (hqm _ (hsc u hu)).1 h)
    rw [hqi, hqi] at h1
    exact mul_left_cancel₀ ht₁0.ne' (mul_right_cancel₀ hwi.ne' h1)
  · cases e
    · simp only [Side.sign] at hs
      rw [hs] at hside hy₀s; right; constructor <;> linarith
    · simp only [Side.sign] at hs
      rw [hs] at hside hy₀s; left; constructor <;> linarith
  · refine isPreconnected_Ioc.image _ (hc.comp (by fun_prop) fun t ht => hgd' _ (hTn t ht))
  · rintro _ ⟨t, ht, rfl⟩
    exact hpH _ (hgd' _ (hTn t ht)) (hsg _ (hTn t ht) (by rw [hmul]; exact ht.1))
  · have h1 : Tendsto (fun t : ℝ => p (g (s * t))) (𝓝[Ioc 0 r₂] 0) (𝓝 (x : ℂ)) := by
      have h2 : ContinuousOn (fun t : ℝ => p (g (s * t))) (Icc 0 r₂) :=
        hc.comp (by fun_prop) fun t ht => hgd' _ (by rw [habs, abs_of_nonneg ht.1]; exact ht.2)
      have h3 := (h2 0 ⟨le_rfl, hr₂0.le⟩).mono Ioc_subset_Icc_self
      have h4 : ContinuousWithinAt (fun t : ℝ => p (g (s * t))) (Ioc 0 r₂) 0 := h3
      have h5 := h4.tendsto
      simpa only [mul_zero, hg0, hp0] using h5
    have hne : (𝓝[Ioc 0 r₂] (0 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hr₂0.ne]; exact ⟨le_rfl, hr₂0.le⟩
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using ⟨t, ht, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, h⟩
    have h : φ (q (t₁ * u)) = p (g (s * t)) := h
    rw [← hφ] at h
    have h1 := hφi (hqm _ (hsc u hu)).1 (mem_clHalf (by simp)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hTn t ht])) h
    have h2 := congrArg Complex.im h1
    rw [hqi, Complex.ofReal_im] at h2
    have h3 : t₁ * u = 0 := (mul_eq_zero.1 h2).resolve_right hwi.ne'
    rw [h3, hq0] at h1
    have h4 : y₀ = s * t := Complex.ofReal_injective h1
    have h5 := congrArg (s * ·) h4
    simp only [hy₀, hmul] at h5
    linarith [ht.1]

end IGBlueprint.Lib.N27_6Fin
