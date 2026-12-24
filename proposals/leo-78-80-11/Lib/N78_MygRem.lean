import IGBlueprint.Lib.N79_1RulLevAna

/-!
# Node 78.1, `BankStep` and `EdgeStep`: one missing boundary point

`hm` maps the half plane onto the half disk `halfDisk 1` and fixes 0; its inverse is `z ↦ ((1+z)/(1-z))² - 1`. `fill`: a harmonic function on the half disk
which has the limit `c` at the real points except 0, and grows at most like a logarithm in the chart `hm`, has the limit `c` at 0 too.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Myg

open IGBlueprint IGBlueprint.Lib.N79_1Rul

/-- The root of `z + 1`. -/
def rt (z : ℂ) : ℂ := Complex.exp (Complex.log (z + 1) / 2)

/-- The map of the half plane onto the half disk. -/
def hm (z : ℂ) : ℂ := (rt z - 1) / (rt z + 1)

/-- Its inverse. -/
def gm (w : ℂ) : ℂ := ((1 + w) / (1 - w)) ^ 2 - 1

theorem im_shift {z : ℂ} (hz : z ∈ H) : 0 < (z + 1).im := by
  have : 0 < z.im := hz
  simpa using this

theorem shift_ne {z : ℂ} (hz : z ∈ H) : z + 1 ≠ 0 := fun h => by
  have := im_shift hz; rw [h] at this; simp at this

theorem rt_sq {z : ℂ} (hz : z ∈ H) : rt z ^ 2 = z + 1 := by
  unfold rt
  rw [← Complex.exp_nat_mul]
  rw [show ((2 : ℕ) : ℂ) * (Complex.log (z + 1) / 2) = Complex.log (z + 1) by push_cast; ring]
  exact Complex.exp_log (shift_ne hz)

theorem rt_pos {z : ℂ} (hz : z ∈ H) : 0 < (rt z).re ∧ 0 < (rt z).im := by
  have h1 : 0 < Complex.arg (z + 1) ∧ Complex.arg (z + 1) < π := by
    have h0 := im_shift hz
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h0.le) fun h => ?_, lt_of_le_of_ne (Complex.arg_le_pi _) fun h => ?_⟩
    · exact h0.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
    · exact h0.ne' (Complex.arg_eq_pi_iff.1 h).2
  have h2 : (Complex.log (z + 1) / 2).im = Complex.arg (z + 1) / 2 := by
    rw [show Complex.log (z + 1) / 2 = Complex.log (z + 1) / ((2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im, Complex.log_im]
  unfold rt
  rw [Complex.exp_re, Complex.exp_im, h2]
  exact ⟨mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [h1.1, Real.pi_pos], by linarith [h1.2]⟩),
    mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith [h1.1]) (by linarith [h1.2]))⟩

theorem rt_ne {z : ℂ} (hz : z ∈ H) : rt z + 1 ≠ 0 := fun h => by
  have h1 := (rt_pos hz).1
  have h2 := congrArg Complex.re h
  simp at h2; linarith

theorem hm_diff : DifferentiableOn ℂ hm H := fun z hz => by
  have h1 : DifferentiableAt ℂ rt z := by
    unfold rt
    have : z + 1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (im_shift hz).ne')
    exact (((differentiableAt_id.add_const 1).clog this).div_const 2).cexp
  exact ((h1.sub_const 1).div (h1.add_const 1) (rt_ne hz)).differentiableWithinAt

theorem gm_hm {z : ℂ} (hz : z ∈ H) : gm (hm z) = z := by
  have h1 := rt_ne hz
  have h2 : (1 + hm z) / (1 - hm z) = rt z := by
    have e1 : 1 + hm z = 2 * rt z / (rt z + 1) := by unfold hm; field_simp; ring
    have e2 : 1 - hm z = 2 / (rt z + 1) := by unfold hm; field_simp; ring
    rw [e1, e2]; field_simp
  unfold gm; rw [h2, rt_sq hz]; ring

theorem hm_inj : InjOn hm H := fun z hz w hw h => by rw [← gm_hm hz, ← gm_hm hw, h]

theorem hm_maps : MapsTo hm H (halfDisk 1) := fun z hz => by
  obtain ⟨h1, h2⟩ := rt_pos hz
  have h0 := rt_ne hz
  have hn : 0 < Complex.normSq (rt z + 1) := Complex.normSq_pos.2 h0
  refine ⟨?_, ?_⟩
  · show 0 < (hm z).im
    unfold hm
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ hn
    simp; nlinarith
  · rw [mem_ball_zero_iff]
    unfold hm
    rw [norm_div, div_lt_one (norm_pos_iff.2 h0), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; nlinarith

/-- Near 0 the inverse is in the half plane, and it does not lose height. -/
theorem gm_facts {w : ℂ} (hw : 0 < w.im) (hn : ‖w‖ < 1 / 2) : gm w ∈ H ∧ w.im / 2 ≤ (gm w).im ∧ hm (gm w) = w := by
  have hsq : w.re * w.re + w.im * w.im < 1 / 4 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hre : |w.re| < 1 / 2 := (Complex.abs_re_le_norm w).trans_lt hn
  obtain ⟨r1, r2⟩ := abs_lt.1 hre
  set d := Complex.normSq (1 - w) with hd
  have hdv : d = (1 - w.re) * (1 - w.re) + w.im * w.im := by rw [hd, Complex.normSq_apply]; simp
  have hd0 : 0 < d := by rw [hdv]; nlinarith
  have hd1 : d < 9 / 4 := by rw [hdv]; nlinarith
  have hne : 1 - w ≠ 0 := Complex.normSq_pos.1 hd0
  set ζ := (1 + w) / (1 - w) with hζ
  have z1 : ζ.re = (1 - (w.re * w.re + w.im * w.im)) / d := by
    rw [hζ, Complex.div_re, ← add_div, ← hd]; congr 1; simp; ring
  have z2 : ζ.im = 2 * w.im / d := by
    rw [hζ, Complex.div_im, ← sub_div, ← hd]; congr 1; simp; ring
  have p1 : 1 / 3 < ζ.re := by rw [z1, lt_div_iff₀ hd0]; linarith
  have p2 : 8 / 9 * w.im ≤ ζ.im := by rw [z2, le_div_iff₀ hd0]; nlinarith
  have gi : (gm w).im = 2 * ζ.re * ζ.im := by
    have : gm w = ζ ^ 2 - 1 := rfl
    rw [this, pow_two, Complex.sub_im, Complex.mul_im, Complex.one_im]; ring
  have p3 : w.im / 2 ≤ (gm w).im := by rw [gi]; nlinarith
  have hH : gm w ∈ H := by show 0 < (gm w).im; linarith
  refine ⟨hH, p3, ?_⟩
  have h1 : rt (gm w) ^ 2 = ζ ^ 2 := by rw [rt_sq hH]; show ζ ^ 2 - 1 + 1 = _; ring
  have h2 : rt (gm w) = ζ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · exact h
    · have := (rt_pos hH).1
      rw [h, Complex.neg_re] at this; linarith
  have h3 : ζ * (1 - w) = 1 + w := by rw [hζ]; field_simp
  unfold hm
  rw [h2, div_eq_iff (by rw [← h2]; exact rt_ne hH)]
  linear_combination h3

theorem gm_tendsto : Tendsto gm (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt gm 0 := by
    unfold gm
    exact ((((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) (by simp)).pow 2).sub continuousAt_const)
  have e : gm 0 = 0 := by simp [gm]
  have := h.tendsto
  rwa [e] at this

/-- **The missing point is filled.** -/
theorem fill {f : ℂ → ℝ} {c : ℝ} (hf : Harmonic (halfDisk 1) f) (hg : ∀ r, chartBound (fun z => f (hm z)) r)
    (hl : ∀ᶠ x : ℝ in 𝓝[≠] 0, Tendsto f (𝓝[H] (x : ℂ)) (𝓝 c)) : Tendsto f (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 c) := by
  obtain ⟨s, hs, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hl)
  obtain ⟨t, ht, h2⟩ := Metric.eventually_nhds_iff.1 (gm_tendsto.eventually (ball_mem_nhds (0 : ℂ) one_pos))
  set r := min s (min t (1 / 2)) with hr
  have r0 : 0 < r := lt_min hs (lt_min ht (by norm_num))
  have r1 : r ≤ s := min_le_left _ _
  have r2 : r ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hh : Harmonic (halfDisk r) fun z => f z - c := fun z hz =>
    (hf z ⟨hz.1, ball_subset_ball (by linarith) hz.2⟩).sub (InnerProductSpace.harmonicAt_const c)
  have hb : chartBound (fun z => f z - c) r := by
    intro u hu
    obtain ⟨C, hC, h3⟩ := hg 2 1 ⟨one_pos, by norm_num⟩
    refine ⟨2 * C + |c|, by positivity, fun z hz => ?_⟩
    have zn : ‖z‖ < r := (mem_ball_zero_iff.1 hz.2).trans hu.2
    have zi : 0 < z.im := hz.1
    obtain ⟨g1, g2, g3⟩ := gm_facts zi (zn.trans_le r3)
    have h4 := h3 (gm z) ⟨g1, h2 (by rw [dist_zero_right]; exact zn.trans_le r2)⟩
    simp only [g3] at h4
    have h5 : -Real.log (gm z).im ≤ 1 + -Real.log z.im := by
      have a1 := Real.log_le_log (by positivity) g2
      rw [Real.log_div zi.ne' (by norm_num)] at a1
      have := Real.log_two_lt_d9
      linarith
    have h6 : max 0 (-Real.log (gm z).im) ≤ 1 + max 0 (-Real.log z.im) := by
      refine max_le (by have := le_max_left 0 (-Real.log z.im); linarith) ?_
      have := le_max_right 0 (-Real.log z.im); linarith
    have h7 : 0 ≤ max 0 (-Real.log z.im) := le_max_left _ _
    calc |f z - c| ≤ |f z| + |c| := abs_sub _ _
      _ ≤ C * (1 + max 0 (-Real.log (gm z).im)) + |c| := by linarith
      _ ≤ C * (1 + (1 + max 0 (-Real.log z.im))) + |c| := by gcongr
      _ ≤ (2 * C + |c|) * (1 + max 0 (-Real.log z.im)) := by nlinarith [abs_nonneg c, mul_nonneg hC.le h7, mul_nonneg (abs_nonneg c) h7]
  have key := (N26_2.removable_access r r0 _ hh hb 0 ⟨by linarith, r0⟩ fun x hx hx0 => by
    have := (h1 (show dist x 0 < s by rw [dist_zero_right, Real.norm_eq_abs]; exact (abs_lt.2 hx).trans_le r1) hx0).sub_const c
    rwa [sub_self] at this).1
  have := key.add_const c
  simpa using this

end IGBlueprint.Lib.N78_Myg
