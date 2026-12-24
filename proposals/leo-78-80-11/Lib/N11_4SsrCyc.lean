import IGBlueprint.Lib.N27_3_Flat
import IGBlueprint.Lib.N79_2EdgeArg

/-! # Node 11.4, `RimStep`, file 1: a conformal map keeps the cyclic order of three points of the line

`Slope X T D`: near each point of `X` the map `T` is the restriction of a holomorphic map with the derivative `D`, `T` is injective on `X` and `D` has no zero.
Along a path `γ` in `X` the slope of `T` at `(γ s, γ t)` has a continuous argument `Θ`, which is symmetric. If `γ s` is a real point `v` with real image `v'`, and
`γ` and its image are in the closed upper half-plane, then `Θ (s, t) - Θ (s, s) = arg (T (γ t) - v') - arg (γ t - v)` (`base_turn`).
For two real points this gives the difference of the two numbers `Θ (s, s)`: `0` if `T` keeps their order, `2π` if not (`pair_turn`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N11_4Ssr

/-- `T` is locally holomorphic on `X`, injective, and `D` is its derivative. -/
structure Slope (X : Set ℂ) (T D : ℂ → ℂ) : Prop where
  loc : ∀ z ∈ X, ∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z r) ∧ ∀ w ∈ X ∩ ball z r, T w = g w ∧ D w = deriv g w
  inj : InjOn T X
  ne : ∀ z ∈ X, D z ≠ 0

/-- The slope at two points. -/
def slp (T D : ℂ → ℂ) (p : ℂ × ℂ) : ℂ := if p.1 = p.2 then D p.1 else (T p.2 - T p.1) / (p.2 - p.1)

variable {X : Set ℂ} {T D : ℂ → ℂ}

theorem slp_symm (z w : ℂ) : slp T D (z, w) = slp T D (w, z) := by
  unfold slp
  by_cases h : z = w
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false]
    rw [← neg_sub (T z), ← neg_sub z, neg_div_neg_eq]

theorem slp_ne (h : Slope X T D) {z w : ℂ} (hz : z ∈ X) (hw : w ∈ X) : slp T D (z, w) ≠ 0 := by
  unfold slp
  by_cases e : z = w
  · simp only [e, ite_true]; exact h.ne w hw
  · simp only [e, ite_false]
    exact div_ne_zero (sub_ne_zero.2 fun k => e (h.inj hw hz k).symm) (sub_ne_zero.2 (Ne.symm e))

theorem slope_cont (h : Slope X T D) : ContinuousOn T X := fun z hz => by
  obtain ⟨r, hr, g, hg, hT⟩ := h.loc z hz
  have h1 : ContinuousWithinAt g X z := (hg.differentiableAt (ball_mem_nhds z hr)).continuousAt.continuousWithinAt
  refine h1.congr_of_eventuallyEq ?_ (hT z ⟨hz, mem_ball_self hr⟩).1
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds z hr)] with w h2 h3 using (hT w ⟨h2, h3⟩).1

theorem slp_cont (h : Slope X T D) : ContinuousOn (slp T D) (X ×ˢ X) := by
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  have hTc := slope_cont h
  by_cases e : z = w
  · subst e
    obtain ⟨r, hr, g, hg, hT⟩ := h.loc z hz
    have ha : AnalyticAt ℂ g z := hg.analyticAt (ball_mem_nhds z hr)
    have h1 : HasStrictDerivAt g (deriv g z) z := ha.hasStrictDerivAt
    have hd : ContinuousAt (deriv g) z := ha.deriv.continuousAt
    show Tendsto _ _ (𝓝 (slp T D (z, z)))
    have e1 : slp T D (z, z) = deriv g z := by simp only [slp, ite_true]; exact (hT z ⟨hz, mem_ball_self hr⟩).2
    rw [e1, Metric.tendsto_nhds]
    intro ε hε
    have h2 := (HasStrictFDerivAt.isLittleO h1.hasStrictFDerivAt).def (half_pos hε)
    have t1 : Tendsto (Prod.fst : ℂ × ℂ → ℂ) (𝓝 (z, z)) (𝓝 z) := continuous_fst.tendsto (z, z)
    have t2 : Tendsto (Prod.snd : ℂ × ℂ → ℂ) (𝓝 (z, z)) (𝓝 z) := continuous_snd.tendsto (z, z)
    have h3 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, z), dist (deriv g p.1) (deriv g z) < ε := (hd.tendsto.comp t1).eventually (ball_mem_nhds _ hε)
    have h4 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, z), p.1 ∈ ball z r ∧ p.2 ∈ ball z r :=
      (t1.eventually (ball_mem_nhds z hr)).and (t2.eventually (ball_mem_nhds z hr))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3, nhdsWithin_le_nhds h4] with p hp k2 k3 k4
    obtain ⟨a, b⟩ := p
    unfold slp
    by_cases e : a = b
    · simp only [e, ite_true]
      rw [(hT b ⟨hp.2, k4.2⟩).2]; exact e ▸ k3
    · simp only [e, ite_false]
      rw [(hT a ⟨hp.1, k4.1⟩).1, (hT b ⟨hp.2, k4.2⟩).1]
      have hne : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm e)
      simp only at k2
      have e2 : (g b - g a) / (b - a) - deriv g z = (g a - g b - (a - b) * deriv g z) / (a - b) := by
        have : a - b ≠ 0 := sub_ne_zero.2 e
        field_simp; ring
      rw [dist_eq_norm, e2, norm_div, div_lt_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 e))]
      exact k2.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (norm_pos_iff.2 (sub_ne_zero.2 e)))
  · have h1 : ContinuousWithinAt (fun p : ℂ × ℂ => (T p.2 - T p.1) / (p.2 - p.1)) (X ×ˢ X) (z, w) := by
      refine ContinuousWithinAt.div (ContinuousWithinAt.sub ?_ ?_) (by fun_prop) (sub_ne_zero.2 (Ne.symm e))
      · exact (hTc w hw).comp (f := fun p : ℂ × ℂ => p.2) (t := X) continuousWithinAt_snd fun p hp => hp.2
      · exact (hTc z hz).comp (f := fun p : ℂ × ℂ => p.1) (t := X) continuousWithinAt_fst fun p hp => hp.1
    refine h1.congr_of_eventuallyEq ?_ (by simp [slp, e])
    have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), p.1 ≠ p.2 := (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds e
    filter_upwards [nhdsWithin_le_nhds h2] with p hp
    simp [slp, hp]

/-- The argument on the closed upper half-plane. -/
theorem arg_cont_up {S : Set ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f S) (h0 : ∀ t ∈ S, f t ≠ 0) (hi : ∀ t ∈ S, 0 ≤ (f t).im) : ContinuousOn (fun t => arg (f t)) S := by
  have h1 : ContinuousOn arg {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := fun z hz => by
    by_cases h : z ∈ slitPlane
    · exact (continuousAt_arg h).continuousWithinAt
    · have h2 : z.re ≤ 0 ∧ z.im = 0 := by simpa [mem_slitPlane_iff, not_or] using h
      have h3 : z.re < 0 := lt_of_le_of_ne h2.1 fun k => hz.2 (Complex.ext k h2.2)
      exact (continuousWithinAt_arg_of_re_neg_of_im_zero h3 h2.2).mono fun w hw => hw.1
  exact h1.comp hf fun t ht => ⟨hi t ht, h0 t ht⟩

theorem arg_up {z : ℂ} (h : 0 ≤ z.im) : arg z ∈ Icc 0 π := ⟨arg_nonneg_iff.2 h, arg_le_pi z⟩

/-- **The continuous argument of the slope along a path.** -/
theorem exists_turn (h : Slope X T D) {γ : ℝ → ℂ} (hγ : Continuous γ) (hX : ∀ t, γ t ∈ X) :
    ∃ Θ : ℝ × ℝ → ℝ, Continuous Θ ∧ (∀ p, slp T D (γ p.1, γ p.2) = ‖slp T D (γ p.1, γ p.2)‖ * exp (Θ p * I)) ∧ ∀ s t, Θ (s, t) = Θ (t, s) := by
  have hc : Continuous fun p : ℝ × ℝ => slp T D (γ p.1, γ p.2) :=
    (slp_cont h).comp_continuous (by fun_prop) fun p => ⟨hX _, hX _⟩
  have hn : ∀ p : ℝ × ℝ, slp T D (γ p.1, γ p.2) ≠ 0 := fun p => slp_ne h (hX _) (hX _)
  obtain ⟨F, hF⟩ := N27_3.exists_log_lift (X := ℝ × ℝ) ⟨_, hc⟩ hn
  have hF : ∀ p : ℝ × ℝ, exp (F p) = slp T D (γ p.1, γ p.2) := hF
  have e1 : ∀ p : ℝ × ℝ, slp T D (γ p.1, γ p.2) = ‖slp T D (γ p.1, γ p.2)‖ * exp ((F p).im * I) := fun p => by
    rw [← hF p, norm_exp, ofReal_exp, ← exp_add, re_add_im]
  refine ⟨fun p => (F p).im, continuous_im.comp F.continuous, e1, fun s t => ?_⟩
  have h1 : ∀ p ∈ (univ : Set (ℝ × ℝ)), ∃ k : ℤ, (F p).im - (F (p.2, p.1)).im = k * (2 * π) := fun p _ => by
    have h2 : exp (F p - F (p.2, p.1)) = 1 := by
      rw [exp_sub, hF, hF, slp_symm (T := T) (D := D) (γ p.1), div_self (hn (p.2, p.1))]
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h2
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa using this
  have h2 : ∀ x ∈ (fun p : ℝ × ℝ => (((F p).im - (F (p.2, p.1)).im : ℝ) : ℂ)) '' univ, ∀ y ∈ (fun p : ℝ × ℝ => (((F p).im - (F (p.2, p.1)).im : ℝ) : ℂ)) '' univ,
      x.re = y.re := by
    refine N79_2.const_of_two_pi (isPreconnected_univ.image _ (Continuous.continuousOn (by fun_prop))) (h := Complex.re) continuous_re.continuousOn ?_
    rintro _ ⟨p, hp, rfl⟩; simpa using h1 p hp
  have h3 := h2 _ ⟨(s, t), trivial, rfl⟩ _ ⟨(s, s), trivial, rfl⟩
  simp only [ofReal_re, sub_self] at h3
  exact sub_eq_zero.1 h3

/-- Two arguments of one number. -/
theorem same_num {z : ℂ} (hz : z ≠ 0) {a b : ℝ} (ha : z = ‖z‖ * exp (a * I)) (hb : z = ‖z‖ * exp (b * I)) : ∃ n : ℤ, a - b = n * (2 * π) := by
  have h0 : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ h0 (ha.symm.trans hb))
  refine ⟨n, ?_⟩
  have h1 := congrArg Complex.im hn
  simp at h1
  linarith

/-- **The turn from a real point.** `S` is an interval with the end `s`, on which the path is away from `v` but at `s`. -/
theorem base_turn {γ : ℝ → ℂ} (hγ : Continuous γ) (hX : ∀ t, γ t ∈ X) (h : Slope X T D) {Θ : ℝ × ℝ → ℝ} (hΘ : Continuous Θ)
    (he : ∀ p, slp T D (γ p.1, γ p.2) = ‖slp T D (γ p.1, γ p.2)‖ * exp (Θ p * I)) {s v v' : ℝ} (hv : γ s = v) (hv' : T (γ s) = v')
    (hD : ∃ c : ℝ, 0 < c ∧ D (γ s) = c) {S : Set ℝ} (hS : IsPreconnected S) (hs : s ∈ closure S) (hne : ∀ t ∈ S, γ t ≠ γ s) (h1 : ∀ t ∈ S, 0 ≤ (γ t).im)
    (h2 : ∀ t ∈ S, 0 ≤ (T (γ t)).im) {t : ℝ} (ht : t ∈ S) : Θ (s, t) - Θ (s, s) = arg (T (γ t) - v') - arg (γ t - v) := by
  have hd : ∀ t ∈ S, γ t - v ≠ 0 := fun t ht => sub_ne_zero.2 (hv ▸ hne t ht)
  have hd' : ∀ t ∈ S, T (γ t) - v' ≠ 0 := fun t ht => sub_ne_zero.2 fun e => hne t ht (h.inj (hX _) (hX _) (e.trans hv'.symm))
  set A : ℝ → ℝ := fun t => arg (T (γ t) - v') - arg (γ t - v) with hA
  have hTc : Continuous fun t => T (γ t) := (slope_cont h).comp_continuous hγ hX
  have cA : ContinuousOn A S := by
    refine ContinuousOn.sub (arg_cont_up (hTc.sub continuous_const).continuousOn hd' fun t ht => ?_)
      (arg_cont_up (hγ.sub continuous_const).continuousOn hd fun t ht => ?_)
    · simpa using h2 t ht
    · simpa using h1 t ht
  have key : ∀ t ∈ S, ∃ k : ℤ, Θ (s, t) - A t = k * (2 * π) := fun t ht => by
    have e1 := he (s, t)
    have e2 : slp T D (γ s, γ t) = (T (γ t) - v') / (γ t - v) := by
      unfold slp; simp only [Ne.symm (hne t ht), ite_false]; rw [hv', hv]
    refine same_num (slp_ne h (hX s) (hX t)) e1 ?_
    rw [e2, norm_div, hA]
    simp only
    push_cast
    rw [sub_mul, exp_sub, div_mul_div_comm, norm_mul_exp_arg_mul_I, norm_mul_exp_arg_mul_I]
  have hconst : ∀ t' ∈ S, Θ (s, t') - A t' = Θ (s, t) - A t := by
    have hc : ContinuousOn (fun t => Θ (s, t) - A t) S := (hΘ.comp (by fun_prop : Continuous fun t : ℝ => (s, t))).continuousOn.sub cA
    have h3 : ∀ x ∈ (fun t => ((Θ (s, t) - A t : ℝ) : ℂ)) '' S, ∀ y ∈ (fun t => ((Θ (s, t) - A t : ℝ) : ℂ)) '' S, x.re = y.re := by
      refine N79_2.const_of_two_pi (hS.image _ (continuous_ofReal.comp_continuousOn hc)) (h := Complex.re) continuous_re.continuousOn ?_
      rintro _ ⟨p, hp, rfl⟩; simpa using key p hp
    exact fun t' ht' => by simpa using h3 _ ⟨t', ht', rfl⟩ _ ⟨t, ht, rfl⟩
  obtain ⟨k, hk⟩ := key t ht
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Θ (s, s) = m * (2 * π) := by
    have e1 := he (s, s)
    have e2 : slp T D (γ s, γ s) = D (γ s) := by simp [slp]
    have hn := slp_ne h (hX s) (hX s)
    obtain ⟨m, hm⟩ := same_num hn e1 (b := 0) (by
      obtain ⟨c, hc, e3⟩ := hD
      rw [e2, ofReal_zero, zero_mul, exp_zero, mul_one, e3, norm_real, Real.norm_of_nonneg hc.le])
    exact ⟨m, by simpa using hm⟩
  -- the limit at `s`
  have h5 : |Θ (s, s) - (Θ (s, t) - A t)| ≤ π := by
    have h6 : Tendsto (fun t' => |Θ (s, t') - (Θ (s, t) - A t)|) (𝓝[S] s) (𝓝 |Θ (s, s) - (Θ (s, t) - A t)|) :=
      ((((hΘ.comp (by fun_prop : Continuous fun t : ℝ => (s, t))).sub continuous_const).abs).tendsto s).mono_left nhdsWithin_le_nhds
    have : (𝓝[S] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hs
    refine le_of_tendsto h6 ?_
    filter_upwards [self_mem_nhdsWithin] with t' ht'
    have h7 := hconst t' ht'
    have e : Θ (s, t') - (Θ (s, t) - A t) = A t' := by linarith
    rw [e, hA]
    have a1 := arg_up (z := T (γ t') - v') (by simpa using h2 t' ht')
    have a2 := arg_up (z := γ t' - v) (by simpa using h1 t' ht')
    exact abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
  have h8 : m = k := by
    rw [hk, hm, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos] at h5
    have h9 : |(m : ℝ) - k| < 1 := by nlinarith [Real.pi_pos, abs_nonneg ((m : ℝ) - k)]
    rw [← Int.cast_sub, ← Int.cast_abs] at h9
    have h10 : |m - k| < 1 := by exact_mod_cast h9
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h10)
  have : Θ (s, t) - A t = Θ (s, s) := by rw [hk, hm, h8]
  linarith

theorem arg_pos {x : ℝ} (h : 0 < x) : arg (x : ℂ) = 0 := arg_ofReal_of_nonneg h.le
theorem arg_neg {x : ℝ} (h : x < 0) : arg (x : ℂ) = π := arg_ofReal_of_neg h

end IGBlueprint.Lib.N11_4Ssr
