import IGBlueprint.Lib.N11_4SemiPartition

/-!
# Node 11.4, the gate step: the half disc over the half plane

`gmap α β w = α w / (1 - β w + w²)` with `0 < α`, `|β| < 2` is injective on the unit disc, fixes `0`, keeps
the sign of the imaginary part, and takes the upper half of the disc together with `(-1, 1)` onto the upper
half plane together with the interval `(-α/(2+β), α/(2-β))`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint
namespace Lib.N11_4FrG

def gden (β : ℝ) (w : ℂ) : ℂ := 1 - β * w + w ^ 2

def gmap (α β : ℝ) (w : ℂ) : ℂ := α * w / gden β w

variable {α β : ℝ}

theorem normSq_lt_one {w : ℂ} (hw : ‖w‖ < 1) : w.re ^ 2 + w.im ^ 2 < 1 := by
  have h : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  rw [Complex.sq_norm, normSq_apply] at h
  nlinarith

theorem gden_re (w : ℂ) : (gden β w).re = 1 - β * w.re + (w.re ^ 2 - w.im ^ 2) := by
  simp [gden, sq]

theorem gden_im (w : ℂ) : (gden β w).im = -(β * w.im) + 2 * w.re * w.im := by
  simp [gden, sq]
  ring

theorem gden_ne (hβ : |β| < 2) {w : ℂ} (hw : ‖w‖ < 1) : gden β w ≠ 0 := by
  intro h
  have h1 := gden_re (β := β) w
  have h2 := gden_im (β := β) w
  rw [h, zero_re] at h1
  rw [h, zero_im] at h2
  have h3 := normSq_lt_one hw
  obtain ⟨b1, b2⟩ := abs_lt.1 hβ
  have h4 : w.im * (2 * w.re - β) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · rw [h5] at h1 h3
    have : w.re ^ 2 < 1 := by linarith
    obtain ⟨c1, c2⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 this)
    nlinarith [mul_pos (sub_pos.2 c2) (by linarith : 0 < 2 + β),
      mul_pos (by linarith : 0 < 1 + w.re) (by linarith : 0 < 2 - β), sq_nonneg (1 - w.re),
      sq_nonneg (1 + w.re)]
  · have : β = 2 * w.re := by linarith
    rw [this] at h1
    nlinarith

theorem gmap_zero : gmap α β 0 = 0 := by simp [gmap]

theorem gmap_im (w : ℂ) :
    (gmap α β w).im = α * w.im * (1 - (w.re ^ 2 + w.im ^ 2)) / normSq (gden β w) := by
  rw [gmap, div_im, im_ofReal_mul, re_ofReal_mul, gden_re, gden_im]
  ring

theorem gmap_im_pos (hα : 0 < α) (hβ : |β| < 2) {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (gmap α β w).im ↔ 0 < w.im := by
  have h1 := normSq_pos.2 (gden_ne hβ hw)
  have h2 : 0 < 1 - (w.re ^ 2 + w.im ^ 2) := by linarith [normSq_lt_one hw]
  rw [gmap_im, div_pos_iff_of_pos_right h1, mul_pos_iff_of_pos_right h2, mul_pos_iff_of_pos_left hα]

theorem gmap_im_nonneg (hα : 0 < α) (hβ : |β| < 2) {w : ℂ} (hw : ‖w‖ < 1) :
    0 ≤ (gmap α β w).im ↔ 0 ≤ w.im := by
  have h1 := normSq_pos.2 (gden_ne hβ hw)
  have h2 : 0 < 1 - (w.re ^ 2 + w.im ^ 2) := by linarith [normSq_lt_one hw]
  rw [gmap_im, le_div_iff₀ h1, zero_mul, mul_nonneg_iff_of_pos_right h2,
    mul_nonneg_iff_of_pos_left hα]

theorem gmap_injOn (hα : 0 < α) (hβ : |β| < 2) : InjOn (gmap α β) (ball 0 1) := by
  intro w hw v hv h
  rw [mem_ball_zero_iff] at hw hv
  have h1 : (α : ℂ) * w * gden β v = α * v * gden β w :=
    (div_eq_div_iff (gden_ne hβ hw) (gden_ne hβ hv)).1 h
  have h2 : (α : ℂ) * ((w - v) * (1 - w * v)) = 0 := by
    unfold gden at h1
    linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (ofReal_ne_zero.2 hα.ne')
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · exact sub_eq_zero.1 h4
    · exfalso
      have h5 : ‖w * v‖ = 1 := by rw [← sub_eq_zero.1 h4, norm_one]
      rw [norm_mul] at h5
      nlinarith [norm_nonneg w, norm_nonneg v]

theorem hasDerivAt_gmap (hβ : |β| < 2) {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (gmap α β) (α * (1 - w ^ 2) / gden β w ^ 2) w := by
  have h0 := gden_ne hβ hw
  have h1 : HasDerivAt (fun y : ℂ => (α : ℂ) * y) (α : ℂ) w := by
    simpa using (hasDerivAt_id w).const_mul (α : ℂ)
  have h2 : HasDerivAt (gden β) (-β + 2 * w) w := by
    have := (((hasDerivAt_id w).const_mul (β : ℂ)).const_sub 1).add (hasDerivAt_pow 2 w)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => rfl)
    simp
  refine (h1.div h2 h0).congr_deriv ?_
  congr 1
  unfold gden
  ring

theorem gmap_deriv_ne (hα : 0 < α) (hβ : |β| < 2) {w : ℂ} (hw : ‖w‖ < 1) :
    (α : ℂ) * (1 - w ^ 2) / gden β w ^ 2 ≠ 0 := by
  refine div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hα.ne') fun h => ?_) (pow_ne_zero 2 (gden_ne hβ hw))
  have h5 : ‖w ^ 2‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_pow] at h5
  nlinarith [norm_nonneg w]

theorem continuousOn_gmap (hβ : |β| < 2) : ContinuousOn (gmap α β) (ball 0 1) := fun _ hw =>
  (hasDerivAt_gmap hβ (mem_ball_zero_iff.1 hw)).continuousAt.continuousWithinAt

theorem gmap_open (hα : 0 < α) (hβ : |β| < 2) {s : Set ℂ} (hs : IsOpen s) (h1 : s ⊆ ball 0 1) :
    IsOpen (gmap α β '' s) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  have hw1 := mem_ball_zero_iff.1 (h1 hw)
  have hd : DifferentiableOn ℂ (gmap α β) (ball 0 1) := fun y hy =>
    (hasDerivAt_gmap hβ (mem_ball_zero_iff.1 hy)).differentiableAt.differentiableWithinAt
  have hstr : HasStrictDerivAt (gmap α β) (deriv (gmap α β) w) w :=
    (hd.analyticAt (isOpen_ball.mem_nhds (h1 hw))).hasStrictDerivAt
  rw [(hasDerivAt_gmap hβ hw1).deriv] at hstr
  rw [← hstr.map_nhds_eq (gmap_deriv_ne hα hβ hw1)]
  exact image_mem_map (hs.mem_nhds hw)

/-- The real diameter goes into the interval. -/
theorem gmap_real (hα : 0 < α) (hβ : |β| < 2) {w : ℂ} (hw : ‖w‖ < 1) (h0 : w.im = 0) :
    (gmap α β w).im = 0 ∧ (gmap α β w).re ∈ Ioo (-(α / (2 + β))) (α / (2 - β)) := by
  have h1 := normSq_lt_one hw
  rw [h0] at h1
  have h2 : w.re ^ 2 < 1 := by linarith
  obtain ⟨c1, c2⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h2)
  obtain ⟨b1, b2⟩ := abs_lt.1 hβ
  have hp : 0 < 1 - β * w.re + w.re ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 c2) (by linarith : 0 < 2 + β),
      mul_pos (by linarith : 0 < 1 + w.re) (by linarith : 0 < 2 - β), sq_nonneg (1 - w.re),
      sq_nonneg (1 + w.re)]
  have e : gmap α β w = ((α * w.re / (1 - β * w.re + w.re ^ 2) : ℝ) : ℂ) := by
    have ew : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h0)
    conv_lhs => rw [ew]
    unfold gmap gden
    push_cast
    rfl
  rw [e]
  refine ⟨ofReal_im _, ?_, ?_⟩
  · rw [ofReal_re, ← neg_div, div_lt_div_iff₀ (by linarith) hp]
    nlinarith [mul_pos hα (pow_pos (by linarith : 0 < 1 + w.re) 2)]
  · rw [ofReal_re, div_lt_div_iff₀ hp (by linarith)]
    nlinarith [mul_pos hα (pow_pos (sub_pos.2 c2) 2)]

/-- The half disc with the diameter covers the half plane with the interval. -/
theorem gmap_surj (hα : 0 < α) (hβ : |β| < 2) {z : ℂ}
    (hz : 0 < z.im ∨ z.im = 0 ∧ z.re ∈ Ioo (-(α / (2 + β))) (α / (2 - β))) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ gmap α β w = z := by
  obtain ⟨b1, b2⟩ := abs_lt.1 hβ
  by_cases hz0 : z = 0
  · exact ⟨0, by simp, by rw [hz0, gmap_zero]⟩
  -- a root of the quadratic equation
  obtain ⟨w, hw⟩ : ∃ w : ℂ, z * (w * w) + (-(β * z + α)) * w + z = 0 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (discrim z (-(β * z + α)) z)
    exact exists_quadratic_eq_zero hz0 ⟨s, hs⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
    exact hz0 hw
  have key : ∀ v : ℂ, z * (v * v) + (-(β * z + α)) * v + z = 0 → ‖v‖ < 1 → gmap α β v = z := by
    intro v hv h1
    rw [gmap, div_eq_iff (gden_ne hβ h1)]
    unfold gden
    linear_combination -hv
  rcases lt_trichotomy ‖w‖ 1 with h | h | h
  · exact ⟨w, h, key w hw h⟩
  · exfalso
    have hsum : w + w⁻¹ = ((2 * w.re : ℝ) : ℂ) := by
      have hc : w⁻¹ = (starRingEnd ℂ) w := by
        rw [Complex.inv_def, normSq_eq_norm_sq, h]
        simp
      rw [hc, add_conj]
    have h1 : z * ((2 * w.re - β : ℝ) : ℂ) = (α : ℂ) := by
      have h2 : z * (w + w⁻¹ - β) = α := by
        field_simp
        linear_combination hw
      rw [hsum] at h2
      push_cast at h2 ⊢
      exact h2
    have hre : z.re * (2 * w.re - β) = α := by
      have := congrArg Complex.re h1
      rwa [re_mul_ofReal, ofReal_re] at this
    have him : z.im * (2 * w.re - β) = 0 := by
      have := congrArg Complex.im h1
      rwa [im_mul_ofReal, ofReal_im] at this
    have hb : |w.re| ≤ 1 := h ▸ abs_re_le_norm w
    obtain ⟨d1, d2⟩ := abs_le.1 hb
    have hne : 2 * w.re - β ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hre
      exact hα.ne hre
    have hzi : z.im = 0 := (mul_eq_zero.1 him).resolve_right hne
    rcases hz with hz | ⟨-, hz1, hz2⟩
    · exact hz.ne' hzi
    · rw [lt_div_iff₀ (by linarith)] at hz2
      rw [← neg_div, div_lt_iff₀ (by linarith)] at hz1
      rcases lt_or_gt_of_ne hne with h3 | h3
      · have h4 : z.re < 0 := by
          by_contra h5
          nlinarith [mul_nonneg (not_lt.1 h5) (neg_nonneg.2 h3.le)]
        nlinarith
      · have h4 : 0 < z.re := by
          by_contra h5
          nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h5)) h3.le]
        nlinarith
  · refine ⟨w⁻¹, by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h, key _ ?_ ?_⟩
    · field_simp
      linear_combination hw
    · rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ h

/-- The end of the interval is the value at `1`. -/
theorem tendsto_gmap_one (hβ : |β| < 2) : Tendsto (gmap α β) (𝓝 1) (𝓝 ((α / (2 - β) : ℝ) : ℂ)) := by
  obtain ⟨b1, b2⟩ := abs_lt.1 hβ
  have e : gden β 1 = ((2 - β : ℝ) : ℂ) := by
    unfold gden
    push_cast
    ring
  have h0 : gden β 1 ≠ 0 := by
    rw [e]
    exact ofReal_ne_zero.2 (by linarith)
  have hc : ContinuousAt (gmap α β) 1 := by
    refine ContinuousAt.div (by fun_prop) ?_ h0
    unfold gden
    fun_prop
  have h1 : gmap α β 1 = ((α / (2 - β) : ℝ) : ℂ) := by
    rw [gmap, e, mul_one, ofReal_div]
  rw [← h1]
  exact hc

/-- A point of the upper half circle where the map is infinite. -/
theorem exists_gpole (hα : 0 < α) (hβ : |β| < 2) : ∃ u : ℂ, ‖u‖ = 1 ∧ 0 < u.im ∧
    ∀ R : ℝ, ∀ᶠ w in 𝓝 u, gden β w ≠ 0 → R < ‖gmap α β w‖ := by
  obtain ⟨b1, b2⟩ := abs_lt.1 hβ
  have hp : 0 < 1 - (β / 2) ^ 2 := by nlinarith
  set y := Real.sqrt (1 - (β / 2) ^ 2) with hy
  have hy0 : 0 < y := Real.sqrt_pos.2 hp
  have hy2 : y ^ 2 = 1 - (β / 2) ^ 2 := Real.sq_sqrt hp.le
  set u : ℂ := ⟨β / 2, y⟩ with hu
  have hn : ‖u‖ = 1 := by
    have : ‖u‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, normSq_apply]
      show β / 2 * (β / 2) + y * y = 1
      nlinarith
    nlinarith [norm_nonneg u]
  have hd : gden β u = 0 := by
    apply Complex.ext
    · rw [gden_re]
      show 1 - β * (β / 2) + ((β / 2) ^ 2 - y ^ 2) = 0
      rw [hy2]
      ring
    · rw [gden_im]
      show -(β * y) + 2 * (β / 2) * y = 0
      ring
  refine ⟨u, hn, hy0, fun R => ?_⟩
  have hc : Continuous (gden β) := by
    unfold gden
    fun_prop
  have h1 : ∀ᶠ w in 𝓝 u, ‖gden β w‖ * (|R| + 1) < α / 2 := by
    have : Tendsto (fun w => ‖gden β w‖ * (|R| + 1)) (𝓝 u) (𝓝 (‖gden β u‖ * (|R| + 1))) :=
      (hc.norm.mul continuous_const).tendsto u
    rw [hd, norm_zero, zero_mul] at this
    exact this.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ w in 𝓝 u, 1 / 2 < ‖w‖ :=
    (continuous_norm.tendsto u).eventually (lt_mem_nhds (by rw [hn]; norm_num))
  filter_upwards [h1, h2] with w hw1 hw2 h0
  have hpos := norm_pos_iff.2 h0
  rw [gmap, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le, lt_div_iff₀ hpos]
  have h3 : R * ‖gden β w‖ ≤ ‖gden β w‖ * (|R| + 1) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self R]) hpos.le
  nlinarith

end Lib.N11_4FrG
end IGBlueprint
