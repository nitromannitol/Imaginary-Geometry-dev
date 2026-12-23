import IGBlueprint.Geometry

/-! ## A holomorphic transition between two half-plane coordinates near a boundary point, as a map of the whole sphere -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1

open IGBlueprint Set Filter Topology Metric Complex
open scoped NNReal Real

theorem half_transition {T : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hT : DifferentiableOn ℂ T U) {x : ℝ}
    (hx : (x:ℂ) ∈ U) (hReal : ∀ z : ℝ, (z:ℂ) ∈ U → (T z).im = 0) (hd : 0 < (deriv T x).re)
    (hsign : 0 < x*(T x).re) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ ball (x:ℂ) r ⊆ U ∧ InjOn T (ball (x:ℂ) r) ∧
      MapsTo T (ball (x:ℂ) r ∩ H) H ∧ (∀ z ∈ ball (x:ℂ) r, (T z).im = 0 ↔ z.im = 0) ∧
      StrictMonoOn (fun z : ℝ => (T z).re) (ofReal ⁻¹' ball (x:ℂ) r) ∧
      (∀ z : ℝ, (z:ℂ) ∈ ball (x:ℂ) r → ∀ s : Side, z ∈ s.ray → (T z).re ∈ s.ray) ∧
      (∃ θ : ℂ → ℝ, Lift (ball (x:ℂ) r) T θ ∧ ∀ v : ℝ, (v:ℂ) ∈ ball (x:ℂ) r → θ v = 0) ∧
      ∃ F : SphereMap, Continuous F ∧ Function.Injective F ∧ ∀ z ∈ ball (x:ℂ) r, F (pt z) = pt (T z) := by
  set d : ℝ := (deriv T x).re with hddef
  have hx0 : x ≠ 0 := fun h => by rw [h, zero_mul] at hsign; exact lt_irrefl _ hsign
  have hTa : AnalyticOnNhd ℂ T U := hT.analyticOnNhd hU
  have hdc : ContinuousAt (deriv T) x := (hTa.deriv _ hx).continuousAt
  have hdx : deriv T x = (d:ℂ) := by
    have h1 : HasDerivAt (fun t : ℝ => (T t).im) (deriv T x).im x := by
      have h := ((hTa _ hx).differentiableAt.hasDerivAt).comp_ofReal
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
    have h2 : (fun t : ℝ => (T t).im) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)] with t ht
      exact hReal t ht
    have h3 : (deriv T x).im = 0 := h1.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq h2)
    exact Complex.ext rfl (by rw [h3, ofReal_im])
  set c : ℝ≥0 := lipschitzExtensionConstant ℂ with hc
  set η : ℝ := d/(2*(c+1)) with hηdef
  have hη : 0 < η := by positivity
  have hηd : η ≤ d/2 := by
    rw [hηdef]
    exact div_le_div_of_nonneg_left hd.le two_pos (by linarith [c.coe_nonneg])
  have hcη : (c:ℝ)*η ≤ d/2 := by
    rw [hηdef]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [c.coe_nonneg]
  have hTx : ContinuousAt (fun z => (T z).re) x :=
    continuous_re.continuousAt.comp (hTa _ hx).continuousAt
  have hsgn : ∀ᶠ z in 𝓝 (x:ℂ), 0 < x*(T z).re :=
    (continuousAt_const.mul hTx).eventually (lt_mem_nhds hsign)
  have hnear : ∀ᶠ z in 𝓝 (x:ℂ), z ∈ U ∧ ‖deriv T z - d‖ < η ∧ 0 < x*(T z).re := by
    refine Filter.Eventually.and (hU.mem_nhds hx) (Filter.Eventually.and ?_ hsgn)
    have h := hdc.sub (continuousAt_const (y := (d:ℂ)))
    have h0 : ‖deriv T x - d‖ < η := by rw [hdx, sub_self, norm_zero]; exact hη
    exact h.norm.eventually (gt_mem_nhds h0)
  obtain ⟨r₀, hr₀, hr₀n⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set r : ℝ := min r₀ (min δ |x|) with hr
  have hr0 : 0 < r := lt_min hr₀ (lt_min hδ (abs_pos.2 hx0))
  have hB : ∀ z ∈ ball (x:ℂ) r, z ∈ U ∧ ‖deriv T z - d‖ < η ∧ 0 < x*(T z).re :=
    fun z hz => hr₀n z (ball_subset_ball (min_le_left _ _) hz)
  have hBU : ball (x:ℂ) r ⊆ U := fun z hz => (hB z hz).1
  have hre : ∀ z ∈ ball (x:ℂ) r, d/2 ≤ (deriv T z).re := by
    intro z hz
    have h1 := abs_re_le_norm (deriv T z - d)
    rw [sub_re, ofReal_re] at h1
    have h2 := (abs_le.1 h1).1
    linarith [(hB z hz).2.1]
  set g : ℂ → ℂ := fun z => T z - d*z with hg
  have hgd : ∀ z ∈ ball (x:ℂ) r, HasDerivAt g (deriv T z - d) z := by
    intro z hz
    have h := ((hTa z (hBU hz)).differentiableAt.hasDerivAt).sub ((hasDerivAt_id z).const_mul (d:ℂ))
    rwa [mul_one] at h
  have hgl : LipschitzOnWith η.toNNReal g (ball (x:ℂ) r) := by
    refine (convex_ball _ _).lipschitzOnWith_of_nnnorm_deriv_le (fun z hz => (hgd z hz).differentiableAt)
      (fun z hz => ?_)
    rw [(hgd z hz).deriv]
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hη.le]
    exact (hB z hz).2.1.le
  obtain ⟨G, hG, hGg⟩ := hgl.extend_finite_dimension
  set F₀ : ℂ → ℂ := fun z => d*z + G z with hF₀
  have hF₀T : ∀ z ∈ ball (x:ℂ) r, F₀ z = T z := by
    intro z hz
    rw [hF₀]
    simp only
    rw [← hGg hz, hg]
    ring
  have hF₀c : Continuous F₀ := (continuous_const.mul continuous_id).add hG.continuous
  have hlow : ∀ z w : ℂ, d/2*‖z-w‖ ≤ ‖F₀ z - F₀ w‖ := by
    intro z w
    have h1 : ‖G z - G w‖ ≤ d/2*‖z-w‖ := by
      have h := hG.dist_le_mul z w
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal _ hη.le] at h
      exact h.trans (mul_le_mul_of_nonneg_right hcη (norm_nonneg _))
    have h2 : ‖(d:ℂ)*(z-w)‖ = d*‖z-w‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hd.le]
    have h3 : F₀ z - F₀ w = d*(z-w) + (G z - G w) := by rw [hF₀]; ring
    have h4 := norm_sub_le (F₀ z - F₀ w) (G z - G w)
    rw [show F₀ z - F₀ w - (G z - G w) = d*(z-w) by rw [h3]; ring, h2] at h4
    linarith
  have hF₀i : Function.Injective F₀ := by
    intro z w h
    have h1 := hlow z w
    rw [h, sub_self, norm_zero] at h1
    have h2 : ‖z-w‖ ≤ 0 := by nlinarith [norm_nonneg (z-w)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  have hF₀inf : Tendsto F₀ (cocompact ℂ) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    have h : Tendsto (fun z : ℂ => d/2*‖z‖ + -‖F₀ 0‖) (comap norm atTop) atTop :=
      tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop (by positivity) tendsto_comap)
    refine tendsto_atTop_mono (fun z => ?_) h
    have h1 := hlow z 0
    rw [sub_zero] at h1
    have h2 := norm_sub_le (F₀ z) (F₀ 0)
    simp only [Function.comp]
    linarith
  -- vertical segments
  have hver : ∀ z ∈ ball (x:ℂ) r, (T z).im = 0 ∧ z.im = 0 ∨ 0 < (T z).im ∧ 0 < z.im ∨
      (T z).im < 0 ∧ z.im < 0 := by
    intro z hz
    have hzx : ‖z - x‖ < r := by rwa [mem_ball, dist_eq_norm] at hz
    have hsq : ∀ t ∈ Icc (0:ℝ) 1, ((z.re:ℂ) + (t*z.im:ℝ)*I) ∈ ball (x:ℂ) r := by
      intro t ht
      rw [mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt ?_ hzx
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      simp [normSq_apply]
      have h1 : t*t ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith [mul_le_mul_of_nonneg_right h1 (mul_self_nonneg z.im)]
    have h0 : (T (z.re:ℂ)).im = 0 := by
      have h := hsq 0 (by simp)
      simp only [zero_mul, ofReal_zero, add_zero] at h
      exact hReal _ (hBU h)
    have hder : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun t : ℝ => (T ((z.re:ℂ) + (t*z.im:ℝ)*I)).im)
        (z.im*(deriv T ((z.re:ℂ) + (t*z.im:ℝ)*I)).re) t := by
      intro t ht
      have h1 : HasDerivAt (fun t : ℝ => (z.re:ℂ) + (t*z.im:ℝ)*I) ((z.im:ℂ)*I) t := by
        have h := (((hasDerivAt_id t).mul_const z.im).ofReal_comp.mul_const I).const_add (z.re:ℂ)
        simpa using h
      have h2 := ((hTa _ (hBU (hsq t ht))).differentiableAt.hasDerivAt).comp t h1
      have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h2
      refine h3.congr_deriv ?_
      simp [mul_im, mul_comm]
    obtain ⟨t, ht, hmv⟩ := exists_hasDerivAt_eq_slope _ _ (zero_lt_one' ℝ)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => hder t (Ioo_subset_Icc_self ht))
    have hz1 : (z.re:ℂ) + ((1:ℝ)*z.im:ℝ)*I = z := by rw [one_mul]; exact re_add_im z
    have hz0 : (z.re:ℂ) + ((0:ℝ)*z.im:ℝ)*I = (z.re:ℂ) := by simp
    rw [hz1, hz0, h0, sub_zero, sub_zero, div_one] at hmv
    have hp : 0 < (deriv T ((z.re:ℂ) + (t*z.im:ℝ)*I)).re :=
      lt_of_lt_of_le (by positivity) (hre _ (hsq t (Ioo_subset_Icc_self ht)))
    rw [← hmv]
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact Or.inr (Or.inr ⟨mul_neg_of_neg_of_pos h hp, h⟩)
    · exact Or.inl ⟨by rw [h, zero_mul], h⟩
    · exact Or.inr (Or.inl ⟨mul_pos h hp, h⟩)
  have hmono : StrictMonoOn (fun z : ℝ => (T z).re) (ofReal ⁻¹' ball (x:ℂ) r) := by
    have hconv : Convex ℝ (ofReal ⁻¹' ball (x:ℂ) r) := (convex_ball _ _).linear_preimage ofRealCLM.toLinearMap
    have hder : ∀ t ∈ ofReal ⁻¹' ball (x:ℂ) r,
        HasDerivAt (fun t : ℝ => (T t).re) (deriv T t).re t := by
      intro t ht
      have h := ((hTa _ (hBU ht)).differentiableAt.hasDerivAt).comp_ofReal
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
    refine strictMonoOn_of_deriv_pos hconv (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => ?_)
    have ht' := interior_subset ht
    rw [(hder t ht').deriv]
    exact lt_of_lt_of_le (by positivity) (hre _ ht')
  have hside : ∀ z : ℝ, (z:ℂ) ∈ ball (x:ℂ) r → ∀ s : Side, z ∈ s.ray → (T z).re ∈ s.ray := by
    intro z hz s hs
    have hzx : |z - x| < |x| := by
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs] at hz
      exact hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : 0 < x*z := by
      rcases lt_or_gt_of_ne hx0 with h | h
      · rw [abs_of_neg h] at hzx
        exact mul_pos_of_neg_of_neg h (by linarith [(abs_lt.1 hzx).2])
      · rw [abs_of_pos h] at hzx
        exact mul_pos h (by linarith [(abs_lt.1 hzx).1])
    have h2 := (hB _ hz).2.2
    have h3 : 0 < z*(T z).re := by
      have h4 : 0 < (x*z)*(x*(T z).re) := mul_pos h1 h2
      have h5 : 0 < (x*x)*(z*(T z).re) := by linear_combination h4
      exact pos_of_mul_pos_right h5 (mul_self_nonneg x)
    have hs' : 0 < s.sign*z := hs
    show 0 < s.sign*(T z).re
    have h6 : 0 < (s.sign*z)*(z*(T z).re) := mul_pos hs' h3
    have h7 : 0 < (z*z)*(s.sign*(T z).re) := by linear_combination h6
    exact pos_of_mul_pos_right h7 (mul_self_nonneg z)
  have harg : ∃ θ : ℂ → ℝ, Lift (ball (x:ℂ) r) T θ ∧ ∀ v : ℝ, (v:ℂ) ∈ ball (x:ℂ) r → θ v = 0 := by
    have hpos : ∀ z ∈ ball (x:ℂ) r, 0 < (deriv T z).re := fun z hz =>
      lt_of_lt_of_le (by positivity) (hre z hz)
    refine ⟨fun z => arg (deriv T z), ⟨fun z hz => ?_, fun z hz => ?_⟩, fun v hv => ?_⟩
    · exact ((continuousAt_arg (Or.inl (hpos z hz))).comp
        (hTa.deriv _ (hBU hz)).continuousAt).continuousWithinAt
    · refine ⟨fun h => ?_, ?_⟩
      · have h1 := hpos z hz
        rw [h, zero_re] at h1
        exact lt_irrefl _ h1
      · rw [show cis (arg (deriv T z)) = Complex.exp (arg (deriv T z)*I) from rfl]
        exact (norm_mul_exp_arg_mul_I _).symm
    · have h1 : HasDerivAt (fun t : ℝ => (T t).im) (deriv T v).im v := by
        have h := ((hTa _ (hBU hv)).differentiableAt.hasDerivAt).comp_ofReal
        exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt v h
      have h2 : (fun t : ℝ => (T t).im) =ᶠ[𝓝 v] fun _ => (0:ℝ) := by
        filter_upwards [continuous_ofReal.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hv)]
          with t ht
        exact hReal t (hBU ht)
      have h3 : (deriv T v).im = 0 := h1.unique ((hasDerivAt_const v (0:ℝ)).congr_of_eventuallyEq h2)
      have h4 : deriv T v = ((deriv T v).re : ℂ) := Complex.ext rfl (by rw [h3, ofReal_im])
      show arg (deriv T v) = 0
      rw [h4]
      exact arg_ofReal_of_nonneg (hpos _ hv).le
  refine ⟨r, hr0, (min_le_right _ _).trans (min_le_left _ _), hBU, fun z hz w hw h => ?_, fun z hz => ?_,
    fun z hz => ?_, hmono, hside, harg, atInfinity F₀, ?_, ?_, fun z hz => ?_⟩
  · exact hF₀i (by rw [hF₀T z hz, hF₀T w hw, h])
  · have hzH : 0 < z.im := hz.2
    show 0 < (T z).im
    rcases hver z hz.1 with h | h | h
    · linarith [h.2]
    · exact h.1
    · linarith [h.2]
  · rcases hver z hz with h | h | h
    · exact iff_of_true h.1 h.2
    · exact iff_of_false h.1.ne' h.2.ne'
    · exact iff_of_false h.1.ne h.2.ne
  · refine (OnePoint.continuous_iff _).2 ⟨?_, OnePoint.continuous_coe.comp hF₀c⟩
    show Tendsto (fun z => ((F₀ z : ℂ) : OnePoint ℂ)) (coclosedCompact ℂ) (𝓝 OnePoint.infty)
    rw [coclosedCompact_eq_cocompact]
    refine Tendsto.comp ?_ hF₀inf
    rw [← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  · exact Option.map_injective hF₀i
  · show pt (F₀ z) = pt (T z)
    rw [hF₀T z hz]

end IGBlueprint.Lib.N79_1
