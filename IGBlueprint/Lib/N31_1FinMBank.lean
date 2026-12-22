import IGBlueprint.Lib.N27_1FinBkF

/-!
# Node 31.1, piece M: the bank chart at the time of the receiver

`bank_now`: let the ray `e` be straightened at the visit `s < q`, isolated in the past up to `q`, and let the point `y` of
the bank `d` of the past up to `q` have the time `s`. Then a small half disc of the cover chart at the same time `q` is a
`Bank`. In `exists_Bank` the chart belongs to a time shortly after `s`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin
open IGBlueprint.Lib.N29_7Fin (Psi Vis Lam Tp)

variable {e : PlaneRay} {q s y r : ℝ} {T : ℝ → ℝ} {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} {δ ε : ℝ} {d : Side}

/-- Inside the ball the straight arc belongs to the past. -/
theorem flat_past (hS : Str e q s F L δ ε) {w : ℂ} (hw : F w ∈ ball (0 : ℂ) ε) (h0 : (F w).im = 0) :
    w ∈ e.trace q := by
  have h3 : |(F w).re| < ε := (Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hw)
  obtain ⟨t, ht, htw⟩ := hS.cover _ (abs_lt.1 h3)
  have h4 : e.η t = w := F.injective (htw.trans (Complex.ext (by simp) (by simp [h0])))
  exact Or.inr ⟨t, ht.2.le.trans hS.le, h4⟩

/-- **Near the visit the chart stays on one side of the arc.** -/
theorem now_side (he : N29_7Fin.Fine e) (hS : Str e q s F L δ ε) (hL : Loc d e q y r T)
    (hb : ∀ w ∈ hdk r, F (ph e q y w) ∈ ball (0 : ℂ) ε) : ∀ w ∈ halfDisk r, d.sign * (F (ph e q y w)).im < 0 := by
  have h2 : ∀ w ∈ halfDisk r, (F (ph e q y w)).im ≠ 0 := fun w hw hi =>
    exp_new he (up_half (y₀ := y) hw) (flat_past hS (hb w (half_hdk hw)) hi)
  have h3 : ContinuousOn (fun w => (F (ph e q y w)).im) (halfDisk r) :=
    Complex.continuous_im.comp_continuousOn (F.continuous.comp_continuousOn (Loc.ph_diff he).continuousOn)
  have hcv : Convex ℝ (halfDisk r) := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have hr := hL.rpos
  have h4 : ((⟨0, r / 2⟩ : ℂ)) ∈ halfDisk r := by
    refine ⟨by show 0 < r / 2; linarith, mem_ball_zero_iff.2 ?_⟩
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    show |(0 : ℝ)| + |r / 2| < r
    rw [abs_zero, abs_of_pos (by linarith)]; linarith
  rcases lt_or_gt_of_ne (h2 _ h4) with h5 | h5
  · refine bank_side he hS le_rfl hL hb (σ := -1) (Or.inr rfl) fun w hw => ?_
    rcases lt_or_gt_of_ne (h2 w hw) with h6 | h6
    · linarith
    · obtain ⟨v, hv1, hv2⟩ := hcv.isPreconnected.intermediate_value h4 hw h3 ⟨h5.le, h6.le⟩
      exact (h2 v hv1 hv2).elim
  · refine bank_side he hS le_rfl hL hb (σ := 1) (Or.inl rfl) fun w hw => ?_
    rcases lt_or_gt_of_ne (h2 w hw) with h6 | h6
    · obtain ⟨v, hv1, hv2⟩ := hcv.isPreconnected.intermediate_value hw h4 h3 ⟨h6.le, h5.le⟩
      exact (h2 v hv1 hv2).elim
    · linarith

/-- **The points near the visit on this side are in the image.** -/
theorem now_near (he : N29_7Fin.Fine e) (hL : Loc d e q y r T) (hz : F (ph e q y 0) = 0)
    (hreal : ∀ x ∈ Ioo (-r) r, (F (ph e q y (x : ℂ))).im = 0)
    (hside : ∀ w ∈ halfDisk r, d.sign * (F (ph e q y w)).im < 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ z in 𝓝 (ph e q y 0), d.sign * (F z).im < 0 → z ∈ ph e q y '' halfDisk ρ := by
  set m := min ρ r / 2 with hm
  have hmin : 0 < min ρ r := lt_min hρ hL.rpos
  have hm0 : 0 < m := half_pos hmin
  have hmr : m < r := by linarith [min_le_right ρ r]
  have hmρ : m ≤ ρ := by linarith [min_le_left ρ r]
  have h0 : (0 : ℂ) ∈ hdk r := ⟨le_rfl, by simpa using hL.rpos⟩
  set K : Set ℂ := {w | 0 ≤ w.im} ∩ closedBall 0 m with hK
  have hKr : K ⊆ hdk r := fun w hw => ⟨hw.1, (mem_closedBall_zero_iff.1 hw.2).trans_lt hmr⟩
  have hclosed : IsClosed {w : ℂ | 0 ≤ w.im} := isClosed_le continuous_const Complex.continuous_im
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_left hclosed
  have hφ : ContinuousOn (fun w => F (ph e q y w)) (hdk r) := F.continuous.comp_continuousOn (hL.ph_cont he)
  have hne : ∀ w ∈ hdk r, w ≠ 0 → F (ph e q y w) ≠ 0 := fun w hw hw0 h =>
    hw0 (hL.ph_inj he hw h0 (F.injective (h.trans hz.symm)))
  -- the outer half circle stays away from the visit
  obtain ⟨c, hc, hcb⟩ : ∃ c > 0, ∀ w ∈ K, ‖w‖ = m → c ≤ ‖F (ph e q y w)‖ := by
    have h1 : IsCompact (K ∩ sphere 0 m) := hKc.inter_right isClosed_sphere
    have h2 : (K ∩ sphere (0 : ℂ) m).Nonempty := by
      refine ⟨(m : ℂ), ⟨show 0 ≤ ((m : ℝ) : ℂ).im by simp, ?_⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0]
      · rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0]
    obtain ⟨w₀, hw₀, hmin'⟩ := h1.exists_isMinOn h2 ((hφ.mono fun w hw => hKr hw.1).norm)
    refine ⟨‖F (ph e q y w₀)‖, norm_pos_iff.2 (hne w₀ (hKr hw₀.1) fun h => ?_), fun w hw hwm =>
      hmin' ⟨hw, mem_sphere_zero_iff_norm.2 hwm⟩⟩
    have := mem_sphere_zero_iff_norm.1 hw₀.2
    rw [h, norm_zero] at this
    exact hm0.ne this
  set V : Set ℂ := ball 0 c ∩ {v | d.sign * v.im < 0} with hV
  set M : Set ℂ := (fun w => F (ph e q y w)) '' halfDisk m with hM
  set C : Set ℂ := (fun w => F (ph e q y w)) '' K with hC
  have hsub : halfDisk m ⊆ halfDisk r := fun w hw => ⟨hw.1, ball_subset_ball hmr.le hw.2⟩
  have hMK : halfDisk m ⊆ K := fun w hw => ⟨(show 0 < w.im from hw.1).le, ball_subset_closedBall hw.2⟩
  have hMo : IsOpen M := by
    have h1 : IsOpen (ph e q y '' halfDisk m) := N24_3Fin.isOpen_image (N26_2.isOpen_halfDisk m) (Loc.ph_diff he)
      ((hL.ph_inj he).mono fun w hw => half_hdk (hsub hw))
    have h2 : M = F '' (ph e q y '' halfDisk m) := (image_image _ _ _).symm
    rw [h2]; exact F.isOpenMap _ h1
  have hCc : IsClosed C := (hKc.image_of_continuousOn (hφ.mono hKr)).isClosed
  have hVC : V ∩ C ⊆ M := by
    rintro v ⟨hv, w, hw, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hw.2).lt_or_eq with h1 | h1
    · rcases (show 0 ≤ w.im from hw.1).lt_or_eq with h2 | h2
      · exact ⟨w, ⟨h2, mem_ball_zero_iff.2 h1⟩, rfl⟩
      · have h3 : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h2])
        have h4 := hreal w.re (abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt (h1.trans hmr)))
        rw [← h3] at h4
        have h5 : d.sign * (F (ph e q y w)).im < 0 := hv.2
        rw [h4, mul_zero] at h5
        exact (lt_irrefl _ h5).elim
    · exact absurd (mem_ball_zero_iff.1 hv.1) (not_lt.2 (hcb w hw h1))
  have hVp : IsPreconnected V := by
    refine Convex.isPreconnected ((convex_ball _ _).inter fun u hu v hv a b ha hb hab => ?_)
    show d.sign * (a • u + b • v).im < 0
    have h1 : d.sign * u.im < 0 := hu
    have h2 : d.sign * v.im < 0 := hv
    have h3 : (a • u + b • v).im = a * u.im + b * v.im := by simp
    rw [h3]
    rcases ha.eq_or_lt with h4 | h4
    · have h5 : b = 1 := by linarith
      rw [← h4, h5]; linarith
    · nlinarith [mul_neg_of_pos_of_neg h4 h1, mul_nonneg hb (neg_nonneg.2 h2.le)]
  -- one common point
  have hVM : (V ∩ M).Nonempty := by
    have h1 : Tendsto (fun w => F (ph e q y w)) (𝓝[halfDisk m] 0) (𝓝 0) := by
      have := (hφ 0 h0).tendsto
      rw [hz] at this
      exact this.mono_left (nhdsWithin_mono _ fun w hw => half_hdk (hsub hw))
    have h2 : (𝓝[halfDisk m] (0 : ℂ)).NeBot := by
      have h3 : halfDisk m = ball 0 m ∩ H := inter_comm _ _
      rw [h3, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hm0))]
      exact N29_7Fin.nhds_H_neBot (y := 0) (by simp)
    obtain ⟨w, hw1, hw2⟩ := ((h1.eventually (ball_mem_nhds _ hc)).and self_mem_nhdsWithin).exists
    exact ⟨_, ⟨hw1, hside w (hsub hw2)⟩, ⟨w, hw2, rfl⟩⟩
  have hVM' : V ⊆ M := hVp.subset_left_of_subset_union hMo hCc.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono hMK)) (fun v hv => by
      by_cases h : v ∈ C
      · exact Or.inl (hVC ⟨hv, h⟩)
      · exact Or.inr h) hVM
  have h1 : F ⁻¹' ball 0 c ∈ 𝓝 (ph e q y 0) := (isOpen_ball.preimage F.continuous).mem_nhds (by
    rw [mem_preimage, hz]; exact mem_ball_self hc)
  filter_upwards [h1] with z hz1 hz2
  obtain ⟨w, hw, hwz⟩ := hVM' ⟨hz1, hz2⟩
  exact ⟨w, ⟨hw.1, ball_subset_ball hmρ hw.2⟩, F.injective hwz⟩

/-- **The bank chart at the time of the receiver.** -/
theorem bank_now (he : N29_7Fin.Fine e) (hS : Str e q s F L δ ε) (hT : Times e q T) (hy : y ∈ Bk d e q)
    (hys : T y = s) : ∃ r, Loc d e q y r T ∧
      Bank d e F L q s r (ph e q y) (Ar e q y) (fun x => T (y + x)) := by
  obtain ⟨r₁, hL₁⟩ := exists_loc he hT hy
  have h0 : (0 : ℂ) ∈ hdk r₁ := ⟨le_rfl, by simpa using hL₁.rpos⟩
  have hp0 : ph e q y 0 = e.η s := by
    have := hL₁.ph_real he (x := 0) ⟨by linarith [hL₁.rpos], hL₁.rpos⟩
    rwa [Complex.ofReal_zero, add_zero, hys] at this
  have hFp : F (ph e q y 0) = 0 := by rw [hp0, hS.zero]
  -- the chart stays in the ball
  have h1 : ContinuousWithinAt (fun w => F (ph e q y w)) (hdk r₁) 0 :=
    (F.continuous.comp_continuousOn (hL₁.ph_cont he)) 0 h0
  obtain ⟨r₂, hr₂, hb⟩ := Metric.mem_nhdsWithin_iff.1 (h1.tendsto (by
    rw [hFp]; exact ball_mem_nhds _ hS.epos))
  have hL := hL₁.shrink (lt_min hL₁.rpos hr₂) (min_le_left _ _)
  set r := min r₁ r₂ with hr
  have hball : ∀ w ∈ hdk r, F (ph e q y w) ∈ ball (0 : ℂ) ε := fun w hw =>
    hb ⟨mem_ball_zero_iff.2 (hw.2.trans_le (min_le_right _ _)), hw.1, hw.2.trans_le (min_le_left _ _)⟩
  have hTm : ∀ x ∈ Ioo (-r) r, T (y + x) ∈ Ioo (s - δ) (s + δ) := fun x hx => time_mem he hS le_rfl hL hball hx
  have hside := now_side he hS hL hball
  have hreal : ∀ x ∈ Ioo (-r) r, (F (ph e q y (x : ℂ))).im = 0 := fun x hx => by
    rw [hL.ph_real he hx]; exact hS.flat _ (Ioo_subset_Icc_self (hTm x hx))
  refine ⟨r, hL, ?_⟩
  exact
    { rpos := hL.rpos
      diff := Loc.ph_diff he
      cont := hL.ph_cont he
      inj := hL.ph_inj he
      out := fun w hw => ⟨Complex.exp_ne_zero _, fun t' ht'q h => exp_new (t := q) he (up_half (y₀ := y) hw)
        (Or.inr ⟨t', ht'q, h.symm⟩)⟩
      time := fun x hx => ⟨(hTm x hx).2.trans_le hS.le, hL.ph_real he hx⟩
      zero := by simp only [add_zero]; exact hys
      tcont := hL.t_cont he
      mono := hL.t_mono
      real := hreal
      incr := hS.mono.mono (by rintro _ ⟨x, hx, rfl⟩; exact Ioo_subset_Icc_self (hTm x hx))
      side := hside
      acont := hL.ar_cont he
      aarg := fun z hz w hw h => hL.ar_arg he hz hw h
      adiag := fun w hw => Loc.ar_diag he hw
      asymm := fun z hz w hw => hL.ar_symm he hz hw
      arc := fun x₁ h₁ x₂ h₂ h => hL.arc he h₁ h₂ h
      near := fun ρ hρ => by rw [← hp0]; exact now_near he hL hFp hreal hside hρ }

end IGBlueprint.Lib.N31_1Fin
