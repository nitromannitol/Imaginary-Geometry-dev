import IGBlueprint.Lib.N30_2FinReflect

/-!
# Argument jumps at a boundary point, and zeros at a dense set of boundary points

The argument `arg (1 - exp (Φ w - it))`, for `Φ` as given by `exists_log_across`, is continuous up to a multiple of
`arg (w - y)`; a function of this form which vanishes at a dense set of boundary points vanishes at `y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib

/-- The argument of `1 - exp (Φ w - it)` near a boundary point: continuous up to a multiple of `arg (w - y)`. -/
theorem tendsto_jump {Φ : ℂ → ℂ} {y t : ℝ} (ha : AnalyticAt ℂ Φ y) (hre : (Φ y).re = 0)
    (hd : (deriv Φ y).re = 0 ∧ 0 < (deriv Φ y).im) :
    ∃ C L : ℝ, Tendsto (fun w => arg (1 - exp (Φ w - t * I)) - C * arg (w - y))
      (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 L) := by
  set F : ℂ → ℂ := fun w => exp (Φ w - t * I) with hF
  have hFd : HasDerivAt F (F y * deriv Φ y) y := (ha.differentiableAt.hasDerivAt.sub_const _).cexp
  have hFn : ‖F y‖ = 1 := by
    rw [hF]
    simp [norm_exp, hre]
  by_cases h1 : F y = 1
  · refine ⟨1, -(π / 2), ?_⟩
    set m : ℂ → ℂ := fun w => -I * dslope F y w with hm
    have hmc : ContinuousAt m y := continuousAt_const.mul (continuousAt_dslope_same.2 hFd.differentiableAt)
    have hmy : m y = ((deriv Φ y).im : ℂ) := by
      have h2 : deriv Φ y = (deriv Φ y).im * I := by
        conv_lhs => rw [← re_add_im (deriv Φ y), hd.1, ofReal_zero, zero_add]
      rw [hm]
      simp only [dslope_same, hFd.deriv, h1, one_mul]
      conv_lhs => rw [h2]
      rw [neg_mul, mul_left_comm, I_mul_I]
      ring
    have hmarg : Tendsto (fun w => arg (m w)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
      have h2 : ContinuousAt (fun w => arg (m w)) y := by
        refine (continuousAt_arg ?_).comp hmc
        rw [hmy]
        exact Or.inl (by simpa using hd.2)
      have h3 := h2.tendsto
      rw [hmy, arg_ofReal_of_nonneg hd.2.le] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have hm0 : ∀ᶠ w in 𝓝[IGBlueprint.H] (y : ℂ), m w ≠ 0 := by
      refine mem_nhdsWithin_of_mem_nhds (hmc.eventually_ne ?_)
      rw [hmy]
      exact_mod_cast hd.2.ne'
    have hsmall : ∀ᶠ w in 𝓝[IGBlueprint.H] (y : ℂ), arg (m w) ∈ Ioo (-(π / 2)) (π / 2) :=
      hmarg.eventually (Ioo_mem_nhds (by linarith [Real.pi_pos]) (by positivity))
    have hsum : Tendsto (fun w => arg (m w) - π / 2) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (-(π / 2))) := by
      simpa using hmarg.sub_const (π / 2)
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hm0, hsmall] with w hw hw0 hws
    have him : 0 < (w - y).im := by simpa using (show 0 < w.im from hw)
    have hv0 : w - y ≠ 0 := fun h => by rw [h] at him; simp at him
    have hv : arg (w - y) ∈ Ioo 0 π := by
      refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun h => ?_,
        lt_of_le_of_ne (arg_le_pi _) fun h => ?_⟩
      · exact him.ne' (arg_eq_zero_iff.1 h.symm).2
      · exact him.ne' (arg_eq_pi_iff.1 h).2
    have hI : arg (-I * (w - y)) = arg (w - y) - π / 2 := by
      rw [arg_mul (neg_ne_zero.2 I_ne_zero) hv0, arg_neg_I]
      · ring
      · rw [arg_neg_I]
        exact ⟨by linarith [hv.1, Real.pi_pos], by linarith [hv.2, Real.pi_pos]⟩
    have hfac : 1 - F w = (-I * (w - y)) * m w := by
      have h2 := sub_smul_dslope F (y : ℂ) w
      rw [smul_eq_mul, h1] at h2
      rw [hm]
      have : -I * (w - y) * (-I * dslope F y w) = -((w - y) * dslope F y w) := by
        linear_combination ((w - y) * dslope F y w) * I_mul_I
      rw [this, h2, neg_sub]
    have h3 : arg (1 - F w) = arg (-I * (w - y)) + arg (m w) := by
      rw [hfac, arg_mul (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hv0) hw0]
      rw [hI]
      exact ⟨by linarith [hv.1, hws.1], by linarith [hv.2, hws.2]⟩
    change arg (m w) - π / 2 = arg (1 - F w) - 1 * arg (w - y)
    rw [h3, hI]
    ring
  · refine ⟨0, arg (1 - F y), ?_⟩
    have hsl : 1 - F y ∈ slitPlane := by
      refine Or.inl ?_
      have h2 : (F y).re ≤ 1 := (re_le_norm _).trans hFn.le
      rw [sub_re, one_re, sub_pos]
      refine lt_of_le_of_ne h2 fun h3 => h1 ?_
      have h4 : (F y).re ^ 2 + (F y).im ^ 2 = 1 := by
        have := Complex.sq_norm (F y)
        rw [hFn, normSq_apply] at this
        nlinarith
      have h5 : (F y).im = 0 := by
        rw [h3] at h4
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      exact Complex.ext h3 h5
    have h3 : ContinuousAt (fun w => 1 - F w) y := continuousAt_const.sub hFd.continuousAt
    have h2 : ContinuousAt (fun w => arg (1 - F w)) y :=
      ContinuousAt.comp (g := arg) (f := fun w => 1 - F w) (continuousAt_arg hsl) h3
    simp only [zero_mul, sub_zero]
    exact h2.tendsto.mono_left nhdsWithin_le_nhds

/-- **Zeros at a dense set of boundary points propagate through an argument jump.** -/
theorem tendsto_zero_of_dense {D : ℂ → ℝ} {y C L δ : ℝ} (hδ : 0 < δ) {Z : Set ℝ}
    (hZ : Ioo (y - δ) (y + δ) ⊆ closure (Ioo (y - δ) (y + δ) ∩ Z))
    (hl : Tendsto (fun w => D w - C * arg (w - y)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 L))
    (h0 : ∀ y' ∈ Ioo (y - δ) (y + δ) ∩ Z, Tendsto D (𝓝[IGBlueprint.H] (y' : ℂ)) (𝓝 0)) :
    Tendsto D (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
  have hne : ∀ x : ℝ, (𝓝[IGBlueprint.H] (x : ℂ)).NeBot := by
    intro x
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    refine ⟨(x : ℂ) + (ε / 2 : ℝ) * I, ?_, ?_⟩
    · show 0 < ((x : ℂ) + (ε / 2 : ℝ) * I).im
      simpa using half_pos hε
    · rw [dist_self_add_right, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
  -- the limit of the continuous part, seen from a nearby boundary point
  have key : ∀ (a b c : ℝ), y - δ ≤ a → a < b → b ≤ y + δ → (a = y ∨ b = y) →
      (∀ y' ∈ Ioo a b, Tendsto (fun w : ℂ => C * arg (w - y)) (𝓝[IGBlueprint.H] (y' : ℂ)) (𝓝 c)) →
      -c = L := by
    intro a b c ha hab hb hend hc
    refine eq_of_forall_dist_le fun ε hε => ?_
    have h1 := hl.eventually (Metric.ball_mem_nhds L hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨η, hη, h2⟩ := h1
    obtain ⟨y', hy'ab, hy'Z, hy'η⟩ : ∃ y' ∈ Ioo a b, y' ∈ Z ∧ |y' - y| < η := by
      set e := min η (b - a) / 2 with he
      have he0 : 0 < e := half_pos (lt_min hη (sub_pos.2 hab))
      have he1 : e < η := (half_lt_self (lt_min hη (sub_pos.2 hab))).trans_le (min_le_left _ _)
      have he2 : e < b - a := (half_lt_self (lt_min hη (sub_pos.2 hab))).trans_le (min_le_right _ _)
      obtain ⟨m, hm, hmy⟩ : ∃ m ∈ Ioo a b, |m - y| = e := by
        rcases hend with rfl | rfl
        · exact ⟨a + e, ⟨by linarith, by linarith⟩, by rw [add_sub_cancel_left, abs_of_pos he0]⟩
        · exact ⟨b - e, ⟨by linarith, by linarith⟩,
            by rw [sub_sub_cancel_left, abs_neg, abs_of_pos he0]⟩
      have hmI : m ∈ Ioo (y - δ) (y + δ) := ⟨by linarith [hm.1], by linarith [hm.2]⟩
      have hopen : IsOpen (Ioo a b ∩ Ioo (y - η) (y + η)) := isOpen_Ioo.inter isOpen_Ioo
      have hmo : m ∈ Ioo a b ∩ Ioo (y - η) (y + η) := by
        have := abs_lt.1 (hmy ▸ he1 : |m - y| < η)
        exact ⟨hm, by linarith [this.1], by linarith [this.2]⟩
      obtain ⟨y', h3, -, h4⟩ := mem_closure_iff.1 (hZ hmI) _ hopen hmo
      exact ⟨y', h3.1, h4, abs_lt.2 ⟨by linarith [h3.2.1], by linarith [h3.2.2]⟩⟩
    have hy'I : y' ∈ Ioo (y - δ) (y + δ) := ⟨by linarith [hy'ab.1], by linarith [hy'ab.2]⟩
    have h3 : Tendsto (fun w => D w - C * arg (w - y)) (𝓝[IGBlueprint.H] (y' : ℂ)) (𝓝 (0 - c)) :=
      (h0 y' ⟨hy'I, hy'Z⟩).sub (hc y' hy'ab)
    rw [zero_sub] at h3
    have := hne y'
    have h4 : -c ∈ closedBall L ε := by
      refine isClosed_closedBall.mem_of_tendsto h3 ?_
      have h5 : ∀ᶠ w in 𝓝 (y' : ℂ), dist w (y : ℂ) < η := by
        refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
        show dist (y' : ℂ) y < η
        rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
        exact hy'η
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h5] with w hw hwη
      exact (mem_ball.1 (h2 hwη hw)).le
    exact mem_closedBall.1 h4
  have hright : -(C * 0) = L := by
    refine key y (y + δ) (C * 0) (by linarith) (by linarith) le_rfl (Or.inl rfl) fun y' hy' => ?_
    have h1 : ContinuousAt (fun w : ℂ => arg (w - y)) y' := by
      refine (continuousAt_arg ?_).comp (continuousAt_id.sub continuousAt_const)
      exact Or.inl (by simpa using hy'.1)
    have h2 : arg ((y' : ℂ) - y) = 0 := by
      rw [← ofReal_sub, arg_ofReal_of_nonneg (by linarith [hy'.1])]
    have h3 := h1.tendsto
    rw [h2] at h3
    exact (h3.mono_left nhdsWithin_le_nhds).const_mul C
  have hleft : -(C * π) = L := by
    refine key (y - δ) y (C * π) le_rfl (by linarith) (by linarith) (Or.inr rfl) fun y' hy' => ?_
    refine Tendsto.const_mul C ?_
    have h1 := tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := (y' : ℂ) - y)
      (by simpa using hy'.2) (by simp)
    refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      show 0 ≤ (w - y).im
      simpa using (show 0 < w.im from hw).le
  have hL : L = 0 := by rw [← hright, mul_zero, neg_zero]
  have hC : C = 0 := by
    have : C * π = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right Real.pi_ne_zero
  subst hL hC
  simpa only [zero_mul, sub_zero] using hl

end IGBlueprint.PrintedP5
