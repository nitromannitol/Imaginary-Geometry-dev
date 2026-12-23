import IGBlueprint.Lib.N79_1FcvArg

/-!
# `HeightStep` of 79.1, part 3: the argument of the derivative goes to zero

`arg_zero`: the argument of `G'` which is small at the top goes to `0` at a real point near which `G` is real.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real ComplexOrder

namespace IGBlueprint.Lib.N79_1Fcv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin

variable {G K : ℂ → ℂ} {θ ρ : ℝ}

/-- The vertical line of `θ`. -/
def ver (θ s : ℝ) : ℂ := (θ : ℂ) + (s : ℂ) * I

theorem ver_im (θ s : ℝ) : (ver θ s).im = s := by simp [ver]

theorem ver_H {s : ℝ} (hs : 0 < s) : ver θ s ∈ H := by show 0 < (ver θ s).im; rwa [ver_im]

theorem ver_cont : Continuous (ver θ) := by unfold ver; fun_prop

theorem ver_ball {s : ℝ} (h0 : 0 ≤ s) (hs : s < ρ) : ver θ s ∈ ball (θ : ℂ) ρ := by
  rw [mem_ball, Complex.dist_eq, ver, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  exact hs

theorem ver_ds {s u : ℝ} (hsu : u ≠ s) : dslope G (ver θ s) (ver θ u) = (G (ver θ u) - G (ver θ s)) / (((u - s : ℝ) : ℂ) * I) := by
  have e : ver θ u - ver θ s = ((u - s : ℝ) : ℂ) * I := by unfold ver; push_cast; ring
  have hne : ver θ u ≠ ver θ s := fun h => by
    have := congrArg Complex.im h
    rw [ver_im, ver_im] at this
    exact hsu this
  rw [dslope_of_ne _ hne, slope_def_field, e]

theorem re_div_I (z : ℂ) {c : ℝ} (hc : c ≠ 0) : (z / ((c : ℂ) * I)).re = z.im / c := by
  have : z / ((c : ℂ) * I) = (z * -I) / (c : ℂ) := by
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
    rw [div_eq_div_iff (mul_ne_zero hc' I_ne_zero) hc']
    linear_combination (z * c) * Complex.I_mul_I
  rw [this, Complex.div_ofReal_re]
  simp

/-- The secant points to the right when the upper value is higher. -/
theorem ver_re {s u : ℝ} (hsu : s < u) (h : (G (ver θ s)).im < (G (ver θ u)).im) : 0 < (dslope G (ver θ s) (ver θ u)).re := by
  rw [ver_ds hsu.ne', re_div_I _ (sub_pos.2 hsu).ne', Complex.sub_im]
  exact div_pos (sub_pos.2 h) (sub_pos.2 hsu)

/-- Near the real line the reflected map goes up on the vertical line. -/
theorem up_near (hρ : 0 < ρ) (hK : DifferentiableOn ℂ K (ball (θ : ℂ) ρ)) (hr : (K θ).im = 0 ∧ 0 < deriv K θ) :
    ∃ δ > 0, δ ≤ ρ ∧ (∀ z ∈ ball (θ : ℂ) δ, 0 < (deriv K z).re) ∧ StrictMonoOn (fun s => (K (ver θ s)).im) (Ico 0 δ) := by
  have hθ : (θ : ℂ) ∈ ball (θ : ℂ) ρ := mem_ball_self hρ
  have h1 : ∀ᶠ z in 𝓝 (θ : ℂ), 0 < (deriv K z).re :=
    (Complex.continuous_re.continuousAt.comp ((hK.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds hθ))).eventually
      (lt_mem_nhds (Complex.lt_def.1 hr.2).1)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨min δ ρ, lt_min hδ hρ, min_le_right _ _, fun z hz => hb z (ball_subset_ball (min_le_left _ _) hz), ?_⟩
  have hd : ∀ s ∈ Ico 0 (min δ ρ), HasDerivAt (fun s => (K (ver θ s)).im) (deriv K (ver θ s)).re s := fun s hs => by
    have h2 := (hK.differentiableAt (isOpen_ball.mem_nhds (ver_ball hs.1 (hs.2.trans_le (min_le_right _ _))))).hasDerivAt
    have h3 : HasDerivAt (ver θ) I s := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I).const_add (θ : ℂ)
      rw [show Complex.ofRealCLM 1 * I = I by simp] at this
      exact this
    have h4 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (h2.comp s h3)
    rw [show Complex.imCLM (deriv K (ver θ s) * I) = (deriv K (ver θ s)).re by simp] at h4
    exact h4
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Ico] at hs
  rw [(hd s ⟨hs.1.le, hs.2⟩).deriv]
  exact hb _ (ver_ball hs.1.le (hs.2.trans_le (min_le_left _ _)))

/-- Every low point of the vertical line is sent below all points over it. -/
theorem low_below (h : Near G) (hρ : 0 < ρ) (hK : DifferentiableOn ℂ K (ball (θ : ℂ) ρ)) (hr : (K θ).im = 0 ∧ 0 < deriv K θ)
    (hKG : EqOn K G (H ∩ ball (θ : ℂ) ρ)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, 0 < (deriv G (ver θ ε)).re ∧ ∀ s, ε < s → (G (ver θ ε)).im < (G (ver θ s)).im := by
  obtain ⟨δ, hδ, hδρ, h1, h2⟩ := up_near hρ hK hr
  have hG : ∀ s ∈ Ioo 0 δ, K (ver θ s) = G (ver θ s) := fun s hs => hKG ⟨ver_H hs.1, ver_ball hs.1.le (hs.2.trans_le hδρ)⟩
  have hdG : ∀ s ∈ Ioo 0 δ, deriv K (ver θ s) = deriv G (ver θ s) := fun s hs =>
    Filter.EventuallyEq.deriv_eq (eventually_of_mem ((H_open.inter isOpen_ball).mem_nhds ⟨ver_H hs.1, ver_ball hs.1.le (hs.2.trans_le hδρ)⟩) hKG)
  obtain ⟨c, hc⟩ := h.far
  obtain ⟨R, hR0, hR⟩ := hc 1 one_pos
  have hhigh : ∀ s, max R (2 - c.im) ≤ s → 1 ≤ (G (ver θ s)).im := fun s hs => by
    have h3 := (Complex.abs_im_le_norm _).trans (hR (ver θ s) (by rw [ver_im]; exact (le_max_left _ _).trans hs))
    rw [Complex.sub_im, Complex.sub_im, ver_im] at h3
    linarith [(abs_le.1 h3).1, (le_max_right R (2 - c.im)).trans hs]
  have hcG : ContinuousOn (fun s => (G (ver θ s)).im) (Icc (δ / 2) (max (δ / 2) (max R (2 - c.im)))) :=
    Complex.continuous_im.comp_continuousOn (h.diff.continuousOn.comp ver_cont.continuousOn fun s hs => ver_H (by linarith [hs.1]))
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (le_max_left _ _)) hcG
  have hx0 : 0 < (G (ver θ x)).im := h.maps (ver_H (by linarith [hx.1]))
  have hlow : ∀ᶠ s in 𝓝 (0 : ℝ), (K (ver θ s)).im < min 1 (G (ver θ x)).im := by
    have h3 : ContinuousAt (fun s => (K (ver θ s)).im) 0 := by
      refine Complex.continuous_im.continuousAt.comp (ContinuousAt.comp ?_ ver_cont.continuousAt)
      exact (hK.differentiableAt (isOpen_ball.mem_nhds (ver_ball le_rfl hρ))).continuousAt
    refine h3.eventually (gt_mem_nhds ?_)
    have e : ver θ 0 = θ := by simp [ver]
    show (K (ver θ 0)).im < _
    rw [e, hr.1]
    exact lt_min one_pos hx0
  obtain ⟨r, hr0, hb⟩ := Metric.eventually_nhds_iff.1 hlow
  refine ⟨min r (δ / 2), lt_min hr0 (by linarith), fun ε hε => ?_⟩
  have hε1 : ε ∈ Ioo 0 δ := ⟨hε.1, by linarith [hε.2.trans_le (min_le_right _ _)]⟩
  refine ⟨by rw [← hdG ε hε1]; exact h1 _ (ver_ball hε1.1.le hε1.2), fun s hs => ?_⟩
  have h4 := hb (show dist ε 0 < r by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2.trans_le (min_le_left _ _))
  rw [hG ε hε1] at h4
  rcases lt_or_ge s δ with h5 | h5
  · have := h2 ⟨hε1.1.le, hε1.2⟩ ⟨(hε1.1.trans hs).le, h5⟩ hs
    simp only at this
    rwa [hG ε hε1, hG s ⟨hε1.1.trans hs, h5⟩] at this
  · rcases le_or_gt (max R (2 - c.im)) s with h6 | h6
    · exact (h4.trans_le (min_le_left _ _)).trans_le (hhigh s h6)
    · exact (h4.trans_le (min_le_right _ _)).trans_le (hm ⟨by linarith, h6.le.trans (le_max_right _ _)⟩)

/-- **The argument of the derivative goes to zero.** -/
theorem arg_zero (h : Near G) (hρ : 0 < ρ) (hK : DifferentiableOn ℂ K (ball (θ : ℂ) ρ))
    (hr : ∀ x : ℝ, (x : ℂ) ∈ ball (θ : ℂ) ρ → (K x).im = 0 ∧ 0 < deriv K x) (hKG : EqOn K G (H ∩ ball (θ : ℂ) ρ))
    {A : ℂ → ℝ} (hA : ContinuousOn A H) (hAa : ∀ z ∈ H, ArgOf (A z) (deriv G z)) (hfar : ∃ R, ∀ z : ℂ, R ≤ z.im → |A z| < 3 * π / 2) :
    Tendsto A (𝓝[H] (θ : ℂ)) (𝓝 0) := by
  have hθ : (θ : ℂ) ∈ ball (θ : ℂ) ρ := mem_ball_self hρ
  obtain ⟨ε₀, hε₀, hlow⟩ := low_below h hρ hK (hr θ hθ) hKG
  obtain ⟨R, hR0, hR⟩ := h.ds_high
  obtain ⟨RA, hRA⟩ := hfar
  have hdc := N29_5Fin.continuousOn_dslope H_open h.diff
  obtain ⟨ℓ, hℓ, he⟩ := N29_5Fin.exists_log_convex (convex_H.prod convex_H) (H_open.prod H_open) (H_nonempty.prod H_nonempty) hdc
    (fun p hp => N29_5Fin.dslope_ne_zero H_open h.diff h.inj hp.1 hp.2)
  have hx : ContinuousOn (fun p => (ℓ p).im) (H ×ˢ H) := Complex.continuous_im.comp_continuousOn hℓ
  have hxa : ∀ p ∈ H ×ˢ H, ArgOf (ℓ p).im (dslope G p.1 p.2) := fun p hp => by
    rw [← he p hp]; exact N66_3Fin.argExp _
  -- the top
  have hTs : {z : ℂ | R ≤ z.im} ×ˢ {z : ℂ | R ≤ z.im} ⊆ H ×ˢ H := prod_mono (fun z hz => lt_of_lt_of_le hR0 hz) (fun z hz => lt_of_lt_of_le hR0 hz)
  have hre1 : ∀ {w : ℂ}, ‖w - 1‖ ≤ 1 / 2 → 0 < w.re := fun {w} hw => by
    have h3 := (Complex.abs_re_le_norm (w - 1)).trans hw
    rw [Complex.sub_re, Complex.one_re] at h3
    linarith [(abs_le.1 h3).1]
  obtain ⟨j, hj⟩ := near_pos ((convex_halfSpace_im_ge R).prod (convex_halfSpace_im_ge R)).isPreconnected (hx.mono hTs) (hdc.mono hTs)
    (fun p hp => hxa p (hTs hp)) fun p hp => hre1 (hR p.1 p.2 hp.1 hp.2)
  obtain ⟨k, hk⟩ := arg_const convex_H.isPreconnected (x := fun z => (ℓ (z, z)).im) (hx.comp (by fun_prop) fun z hz => ⟨hz, hz⟩) hA
    (fun z hz => by have := hxa (z, z) ⟨hz, hz⟩; rwa [dslope_same] at this) hAa
  have hkj : k = j := by
    set z := ver θ (max R RA) with hz
    have hz1 : R ≤ z.im := by rw [hz, ver_im]; exact le_max_left _ _
    have h1 := hj (z, z) ⟨hz1, hz1⟩
    have h2 := hRA z (by rw [hz, ver_im]; exact le_max_right _ _)
    have h3 := hk z (lt_of_lt_of_le hR0 hz1)
    rw [h3] at h1
    rw [abs_lt] at h1 h2
    have hp := Real.pi_pos
    have a1 : (k : ℝ) - j < 1 := by by_contra hn; nlinarith [not_lt.1 hn, h1.2, h2.1]
    have a2 : (j : ℝ) - k < 1 := by by_contra hn; nlinarith [not_lt.1 hn, h1.1, h2.2]
    have b1 : k - j < 1 := by exact_mod_cast a1
    have b2 : j - k < 1 := by exact_mod_cast a2
    omega
  -- the low points
  have key : ∀ ε ∈ Ioo 0 ε₀, |A (ver θ ε)| < π / 2 := fun ε hε => by
    obtain ⟨hd0, hup⟩ := hlow ε hε
    have hcI : ContinuousOn (fun s => (G (ver θ s)).im) (Icc ε (max ε R)) :=
      Complex.continuous_im.comp_continuousOn (h.diff.continuousOn.comp ver_cont.continuousOn fun s hs => ver_H (hε.1.trans_le hs.1))
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcI).bddAbove
    obtain ⟨c, hc⟩ := h.far
    obtain ⟨R₁, -, hR₁⟩ := hc 1 one_pos
    set T := max (max ε R + 1) (max R₁ (M + 2 - c.im)) with hT
    have hT1 : max ε R + 1 ≤ T := le_max_left _ _
    have hTε : ε < T := by linarith [le_max_left ε R]
    have hTR : R < T := by linarith [le_max_right ε R]
    have hTM : M < (G (ver θ T)).im := by
      have h3 := (Complex.abs_im_le_norm _).trans (hR₁ (ver θ T) (by rw [ver_im]; exact (le_max_left _ _).trans (le_max_right _ _)))
      rw [Complex.sub_im, Complex.sub_im, ver_im] at h3
      have h4 : M + 2 - c.im ≤ T := (le_max_right _ _).trans (le_max_right _ _)
      linarith [(abs_le.1 h3).1]
    set S₁ := (fun s => (ver θ ε, ver θ s)) '' Icc ε T with hS₁
    set S₂ := (fun s => (ver θ s, ver θ T)) '' Icc ε T with hS₂
    have hSc : IsPreconnected (S₁ ∪ S₂) := by
      refine IsPreconnected.union (ver θ ε, ver θ T) ⟨T, ⟨hTε.le, le_rfl⟩, rfl⟩ ⟨ε, ⟨le_rfl, hTε.le⟩, rfl⟩ ?_ ?_
      · exact isPreconnected_Icc.image _ (continuous_const.prodMk ver_cont).continuousOn
      · exact isPreconnected_Icc.image _ (ver_cont.prodMk continuous_const).continuousOn
    have hSH : S₁ ∪ S₂ ⊆ H ×ˢ H := by
      rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨ver_H hε.1, ver_H (hε.1.trans_le hs.1)⟩
      · exact ⟨ver_H (hε.1.trans_le hs.1), ver_H (hε.1.trans hTε)⟩
    have hre : ∀ p ∈ S₁ ∪ S₂, 0 < (dslope G p.1 p.2).re := by
      rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · rcases hs.1.lt_or_eq with h3 | h3
        · exact ver_re h3 (hup s h3)
        · subst h3; simpa using hd0
      · rcases le_or_gt R s with h3 | h3
        · exact hre1 (hR _ _ (by rw [ver_im]; exact h3) (by rw [ver_im]; exact hTR.le))
        · exact ver_re (h3.trans hTR) ((hM ⟨s, ⟨hs.1, h3.le.trans (le_max_right _ _)⟩, rfl⟩).trans_lt hTM)
    obtain ⟨j', hj'⟩ := near_pos hSc (hx.mono hSH) (hdc.mono hSH) (fun p hp => hxa p (hSH hp)) hre
    have h1 := hj' (ver θ ε, ver θ ε) (Or.inl ⟨ε, ⟨le_rfl, hTε.le⟩, rfl⟩)
    have h2 := hj' (ver θ T, ver θ T) (Or.inr ⟨T, ⟨hTε.le, le_rfl⟩, rfl⟩)
    have h3 := hj (ver θ T, ver θ T) ⟨by show R ≤ _; rw [ver_im]; exact hTR.le, by show R ≤ _; rw [ver_im]; exact hTR.le⟩
    have h4 := hk (ver θ ε) (ver_H hε.1)
    have h5 := int_eq h2 h3 (by rw [sub_self, abs_zero]; exact Real.pi_pos.le)
    rwa [h4, h5, hkj, add_sub_cancel_right] at h1
  -- the limit
  obtain ⟨n, δ, hδ, -, -, hn⟩ := N67_1Fin.lift_const (G := K) (μ := A) (x := θ) isOpen_ball hK hr
    ⟨hA.mono inter_subset_right, fun z hz => by
      rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem ((H_open.inter isOpen_ball).mem_nhds ⟨hz.2, hz.1⟩) hKG)]
      exact hAa z hz.2⟩ hθ
  have hlim := hn θ (mem_ball_self hδ)
  have hv : Tendsto (ver θ) (𝓝[>] 0) (𝓝[H] (θ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ver_H hs⟩
    have := (ver_cont (θ := θ)).tendsto 0
    rw [show ver θ 0 = θ by simp [ver]] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hle : |(n : ℝ) * (2 * π)| ≤ π / 2 := le_of_tendsto ((hlim.comp hv).abs) (by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact (key ε hε).le)
  have hn0 : n = 0 := by
    by_contra h0
    have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hle
    nlinarith [Real.pi_pos]
  rwa [hn0, Int.cast_zero, zero_mul] at hlim

end IGBlueprint.Lib.N79_1Fcv
