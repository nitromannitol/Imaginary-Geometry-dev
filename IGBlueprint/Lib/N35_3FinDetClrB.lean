import IGBlueprint.Lib.N35_3FinDetClr

/-!
# Node 35.3: the clearance of a half disc at `1`
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

variable {W : Angle} {τ : ℝ≥0}

/-- The Poisson kernel at a point near the circle is at most its distance to the circle times the
kernel at a fixed point, at every time. -/
theorem kernel_compare35 (hW : Continuous W) (hτ : 0 < τ) {r : ℝ} (hr : 0 < r)
    (hmap : ∀ ζ ∈ ball (0:ℂ) r ∩ H, ex35 ζ ∈ radialDomain W τ) {s : ℝ≥0} (hs : s ≤ τ) {w w₀ : ℂ}
    (hw : ‖w‖ ≤ r/4) (hwi : 0 < w.im) (hw₀ : ‖w₀‖ ≤ r/4) (hw₀i : 0 < w₀.im) :
    (1 - ‖radialMap W s (ex35 w)‖^2)/‖radialMap W s (ex35 w) - cis (W s)‖^2 * w₀.im ≤
      108 * (w.im * ((1 - ‖radialMap W s (ex35 w₀)‖^2)/
        ‖radialMap W s (ex35 w₀) - cis (W s)‖^2)) := by
  have hin : ∀ {a : ℂ}, ‖a‖ ≤ r/4 → 0 < a.im → ex35 a ∈ radialDomain W τ := fun ha hai =>
    hmap _ ⟨mem_ball_zero_iff.2 (by linarith), hai⟩
  have h1 := hasDeriv_logMod35 (hin hw hwi) (Complex.exp_ne_zero _) hs
  have h2 := hasDeriv_logMod35 (hin hw₀ hw₀i) (Complex.exp_ne_zero _) hs
  have h3 := ((h2.const_mul w.im).const_mul 108).sub (h1.mul_const w₀.im)
  have hτ' : (0:ℝ) < τ := NNReal.coe_pos.2 hτ
  have hm : MonotoneOn (fun t : ℝ => 108 * (w.im * logMod35 W t.toNNReal (ex35 w₀)) -
      logMod35 W t.toNNReal (ex35 w) * w₀.im) (Icc 0 (τ:ℝ)) := by
    intro a _ b hb hab
    have h := increment_compare35 hW hr hmap (Real.toNNReal_le_toNNReal hab)
      (Real.toNNReal_le_iff_le_coe.2 hb.2) hw hwi hw₀ hw₀i
    show 108 * (w.im * logMod35 W a.toNNReal (ex35 w₀)) - logMod35 W a.toNNReal (ex35 w) * w₀.im ≤
      108 * (w.im * logMod35 W b.toNNReal (ex35 w₀)) - logMod35 W b.toNNReal (ex35 w) * w₀.im
    linarith
  have hsI : (s:ℝ) ∈ Icc (0:ℝ) τ := ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩
  have h4 := h3.derivWithin (uniqueDiffOn_Icc hτ' _ hsI)
  have h5 : 0 ≤ derivWithin (fun t : ℝ => 108 * (w.im * logMod35 W t.toNNReal (ex35 w₀)) -
      logMod35 W t.toNNReal (ex35 w) * w₀.im) (Icc 0 (τ:ℝ)) s := hm.derivWithin_nonneg
  have h6 := h5.trans_eq h4
  linarith

/-- Clearance up to time `τ`, in the exponential chart. -/
theorem clearance_chart35 (hW : Continuous W) (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hmap : ∀ ζ ∈ ball (0:ℂ) r ∩ H, ex35 ζ ∈ radialDomain W τ) :
    ∃ c > 0, ∀ s ≤ τ, ∀ w : ℂ, ‖w‖ ≤ r/4 → 0 < w.im →
      c ≤ ‖radialMap W s (ex35 w) - cis (W s)‖ := by
  obtain ⟨w₀, hw₀e⟩ : ∃ w₀ : ℂ, w₀ = ((r/4 : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  have hw₀i : w₀.im = r/4 := by rw [hw₀e]; simp
  have hw₀n : ‖w₀‖ ≤ r/4 := by
    rw [hw₀e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hp₀ : 0 < w₀.im := by linarith
  have hin : ∀ {a : ℂ}, ‖a‖ ≤ r/4 → 0 < a.im → ex35 a ∈ radialDomain W τ := fun ha hai =>
    hmap _ ⟨mem_ball_zero_iff.2 (by linarith), hai⟩
  -- the kernel at the fixed point is bounded
  obtain ⟨c₀, hc₀, δ₀, hδ₀, h₀⟩ := clearance35 W hW τ (ex35 w₀) (hin hw₀n hp₀)
  have hP₀ : ∀ s ≤ τ, (1 - ‖radialMap W s (ex35 w₀)‖^2)/
      ‖radialMap W s (ex35 w₀) - cis (W s)‖^2 ≤ 1/c₀^2 := by
    intro s hs
    have h1 := (h₀ s (by linarith [NNReal.coe_le_coe.2 hs])).2
    refine div_le_div₀ zero_le_one ?_ (by positivity) (by gcongr)
    linarith [sq_nonneg ‖radialMap W s (ex35 w₀)‖]
  obtain ⟨C, hCe⟩ : ∃ C : ℝ, C = 108 * (1/c₀^2) / w₀.im := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hCe]; positivity
  obtain ⟨e, hee⟩ : ∃ e : ℝ, e = -logMod35 W τ (ex35 w₀) / (108 * w₀.im) := ⟨_, rfl⟩
  have he : 0 < e := by
    rw [hee]
    exact div_pos (neg_pos.2 (logMod_bounds35 (hin hw₀n hp₀) le_rfl le_rfl).2.2) (by positivity)
  obtain ⟨a, hae⟩ : ∃ a : ℝ, a = 2*e/(1+2*e) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [hae]; positivity
  refine ⟨Real.sqrt (a/C), Real.sqrt_pos.2 (div_pos ha hC), fun s hs w hw hwi => ?_⟩
  have hz := hin hw hwi
  have hy1 : w.im ≤ 1 := by
    have := (le_abs_self _).trans (Complex.abs_im_le_norm w)
    linarith
  set g := radialMap W s (ex35 w) with hg
  have hg0 : 0 < ‖g‖ := norm_pos_iff.2 (radialMap_ne_zero35 hz (Complex.exp_ne_zero _) hs)
  -- the kernel
  have hK : (1 - ‖g‖^2)/‖g - cis (W s)‖^2 ≤ C * w.im := by
    have h1 := kernel_compare35 hW hτ hr hmap hs hw hwi hw₀n hp₀
    have h2 := mul_le_mul_of_nonneg_left (hP₀ s hs) (mul_pos (by norm_num : (0:ℝ) < 108) hwi).le
    have h3 : C * w.im = 108 * w.im * (1/c₀^2) / w₀.im := by rw [hCe]; ring
    rw [h3, le_div_iff₀ hp₀]
    linarith
  -- the modulus
  have hE : e * w.im ≤ -logMod35 W τ (ex35 w) := by
    have h1 := logMod_compare35 hW hr hmap hw₀n hp₀ hw hwi
    rw [hee, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hlog : Real.log (‖g‖^2) ≤ -(2 * (e * w.im)) := by
    have h1 := (logMod_bounds35 hz hs le_rfl).2.1
    have h2 : logMod35 W s (ex35 w) = Real.log ‖g‖ := rfl
    rw [h2] at h1
    rw [Real.log_pow]
    push_cast
    linarith
  have hmod : a * w.im ≤ 1 - ‖g‖^2 := by
    have h1 : ‖g‖^2 ≤ Real.exp (-(2 * (e * w.im))) := (Real.log_le_iff_le_exp (by positivity)).1 hlog
    have hx : 0 < 2 * (e * w.im) := by positivity
    have h2 : Real.exp (-(2 * (e * w.im))) ≤ 1/(1 + 2 * (e * w.im)) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp (2*(e*w.im))])
    have h3 : a * w.im ≤ 1 - 1/(1 + 2 * (e * w.im)) := by
      have e1 : 1 - 1/(1 + 2 * (e * w.im)) = 2 * e * w.im/(1 + 2 * (e * w.im)) := by
        field_simp
        ring
      rw [e1, hae, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_left (by positivity) (by linarith) ?_
      nlinarith
    linarith
  have hd : 0 < ‖g - cis (W s)‖ := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have h1 : ‖g‖ < 1 := norm_radialMap_lt35 hz hs
    rw [h, norm_cis] at h1
    exact lt_irrefl _ h1
  rw [div_le_iff₀ (by positivity)] at hK
  refine Real.sqrt_le_iff.2 ⟨hd.le, ?_⟩
  rw [div_le_iff₀ hC]
  have h7 : a * w.im ≤ (‖g - cis (W s)‖^2 * C) * w.im := by linarith
  exact le_of_mul_le_mul_right h7 hwi

/-- Clearance up to time `τ`. -/
theorem clearance_upto35 (hW : Continuous W) (h1 : cis (W 0) ≠ 1) {η : ℝ} (hη : 0 < η)
    (hdom : ball (1:ℂ) η ∩ D ⊆ radialDomain W τ) :
    ∃ c > 0, ∃ η' > 0, η' ≤ η ∧ ∀ s ≤ τ, ∀ z ∈ ball (1:ℂ) η' ∩ D,
      c ≤ ‖radialMap W s z - cis (W s)‖ := by
  rcases eq_or_lt_of_le (zero_le (a := τ)) with h0 | hτ
  · -- at time zero nothing has moved
    have hd : 0 < ‖1 - cis (W 0)‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h1))
    refine ⟨‖1 - cis (W 0)‖/2, half_pos hd, min η (‖1 - cis (W 0)‖/2), lt_min hη (half_pos hd),
      min_le_left _ _, fun s hs z hz => ?_⟩
    have hs0 : s = 0 := le_antisymm (hs.trans h0.symm.le) (zero_le (a := s))
    rw [hs0, radialMap_time_zero35 hz.2]
    have h2 : ‖z - 1‖ < ‖1 - cis (W 0)‖/2 := by
      rw [← dist_eq_norm]
      exact lt_of_lt_of_le hz.1 (min_le_right _ _)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) z (cis (W 0))
    rw [norm_sub_rev 1 z] at h3
    linarith
  have hexc : Continuous ex35 := by
    unfold ex35
    fun_prop
  have hex0 : ex35 0 = 1 := by simp [ex35]
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage hexc) 0
    (show ex35 0 ∈ ball (1:ℂ) η by rw [hex0]; exact mem_ball_self hη)
  have hr : 0 < min r₀ 1 := lt_min hr₀ one_pos
  have hmap : ∀ ζ ∈ ball (0:ℂ) (min r₀ 1) ∩ H, ex35 ζ ∈ radialDomain W τ := by
    intro ζ hζ
    refine hdom ⟨hball (ball_subset_ball (min_le_left _ _) hζ.1), mem_ball_zero_iff.2 ?_⟩
    have : 0 < ζ.im := hζ.2
    rw [norm_ex35, Real.exp_lt_one_iff]
    linarith
  obtain ⟨c, hc, H'⟩ := clearance_chart35 hW hτ hr (min_le_right _ _) hmap
  -- a logarithm near `1`
  have hlc : ContinuousAt (fun z : ℂ => ‖Complex.log z‖) 1 :=
    (continuousAt_clog Complex.one_mem_slitPlane).norm
  have hev : ∀ᶠ z in 𝓝 (1:ℂ), ‖Complex.log z‖ < min r₀ 1/4 :=
    hlc.eventually_lt continuousAt_const (by simpa using hr)
  obtain ⟨η₁, hη₁, hη₁s⟩ := Metric.eventually_nhds_iff.1 (hev.and (isOpen_ne.mem_nhds
    (one_ne_zero : (1:ℂ) ≠ 0)))
  refine ⟨c, hc, min η η₁, lt_min hη hη₁, min_le_left _ _, fun s hs z hz => ?_⟩
  obtain ⟨hz1, hz0⟩ := hη₁s (lt_of_lt_of_le (mem_ball.1 hz.1) (min_le_right _ _))
  have hz0 : z ≠ 0 := hz0
  have he : ex35 (-Complex.I * Complex.log z) = z := by
    rw [ex35, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, Complex.exp_log hz0]
  have h := H' s hs (-Complex.I * Complex.log z)
    (by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hz1.le) (by
      have h2 : Real.log ‖z‖ < 0 :=
        Real.log_neg (norm_pos_iff.2 hz0) (mem_ball_zero_iff.1 hz.2)
      have h3 : (-Complex.I * Complex.log z).im = -Real.log ‖z‖ := by
        simp [Complex.log_re]
      rw [h3]
      linarith)
  rwa [he] at h

theorem clearancePole35 : ClearancePole35 := by
  intro W hW h1 τ η hη hdom
  obtain ⟨c, hc, η', hη', hle, H'⟩ := clearance_upto35 hW h1 hη hdom
  have hε : 0 < min c 1 := lt_min hc one_pos
  obtain ⟨δ, hδ, F⟩ := forward35 W hW τ (min c 1) hε (min_le_right _ _)
  refine ⟨min c 1/2, half_pos hε, η', hη', δ, hδ, fun x hx z hz => ?_⟩
  have hzτ : z ∈ radialDomain W τ := hdom ⟨ball_subset_ball hle hz.1, hz.2⟩
  rcases le_total x τ with h | h
  · refine ⟨N21_3.radialDomain_anti h hzτ, ?_⟩
    have := (min_le_left c 1).trans (H' x h z hz)
    linarith
  · obtain ⟨y₀, hy₀⟩ := hzτ
    have h2 := (min_le_left c 1).trans (H' τ le_rfl z hz)
    rw [radialMap_eq hy₀] at h2
    obtain ⟨y, hy, hd⟩ := F τ x h (by linarith) hx z y₀ hy₀ h2
    exact ⟨⟨y, hy⟩, by rwa [radialMap_eq hy]⟩

end IGBlueprint.Lib.N35_3
