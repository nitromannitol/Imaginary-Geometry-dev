import IGBlueprint.Lib.N27_6FinPla
import IGBlueprint.Lib.N27_1FinBkD

/-!
# Node 27.6: the exterior chart on a half disc

`half_chart`: a map of a half disc into the logarithmic exterior of the trace, which runs along the trace on the real segment, factors
through the cover map, and the factor is real there. It is `N29_7Fin.exists_chart` composed with a map of the half disc to `H`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N29_7Fin (Psi Vis Lam Half half_of_H half_of_W)
open IGBlueprint.Lib.N27_1Fin (hdk hdk_cases)

/-- The first quadrant coordinate of the unit half disc. -/
def qd (z : ℂ) : ℂ := (1 + z) / (1 - z)

/-- Its inverse. -/
def dq (w : ℂ) : ℂ := (w - 1) / (w + 1)

theorem qd_dq {w : ℂ} (hw : 0 < w.re) : qd (dq w) = w := by
  have h1 : w + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  unfold qd dq
  have h2 : 1 - (w - 1) / (w + 1) ≠ 0 := by
    have : 1 - (w - 1) / (w + 1) = 2 / (w + 1) := by field_simp; ring
    rw [this]; exact div_ne_zero two_ne_zero h1
  field_simp
  ring

theorem ne_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := fun h => by
  rw [← sub_eq_zero.1 h, norm_one] at hz; exact lt_irrefl _ hz

theorem dq_qd {z : ℂ} (hz : ‖z‖ < 1) : dq (qd z) = z := by
  have h1 := ne_one hz
  unfold qd dq
  have h2 : (1 + z) / (1 - z) + 1 ≠ 0 := by
    have : (1 + z) / (1 - z) + 1 = 2 / (1 - z) := by field_simp; ring
    rw [this]; exact div_ne_zero two_ne_zero h1
  field_simp
  ring

theorem qd_parts {z : ℂ} (hz : ‖z‖ < 1) : 0 < (qd z).re ∧ ∃ c > 0, (qd z).im = c * z.im := by
  have h1 := ne_one hz
  have h2 : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 h1
  have h3 : z.re * z.re + z.im * z.im < 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at this
    rw [this]; nlinarith [norm_nonneg z]
  constructor
  · unfold qd
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ h2
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im]
    nlinarith
  · refine ⟨2 / Complex.normSq (1 - z), by positivity, ?_⟩
    unfold qd
    rw [Complex.div_im]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im]
    field_simp
    ring

theorem dq_parts {w : ℂ} (hw : 0 < w.re) : ‖dq w‖ < 1 ∧ ∃ c > 0, (dq w).im = c * w.im := by
  have h1 : w + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have h2 : 0 < Complex.normSq (w + 1) := Complex.normSq_pos.2 h1
  constructor
  · unfold dq
    rw [norm_div, div_lt_one (norm_pos_iff.2 h1)]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im]
    nlinarith
  · refine ⟨2 / Complex.normSq (w + 1), by positivity, ?_⟩
    unfold dq
    rw [Complex.div_im]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im]
    field_simp
    ring

/-- The square root. -/
def rt (w : ℂ) : ℂ := Complex.exp (Complex.log w / 2)

theorem rt_sq {w : ℂ} (hw : w ≠ 0) : rt w ^ 2 = w := by
  unfold rt
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log w / 2) = Complex.log w by push_cast; ring, Complex.exp_log hw]

theorem rt_re {w : ℂ} (hw : w ∈ Complex.slitPlane) : 0 < (rt w).re := by
  unfold rt
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 : -π < w.arg ∧ w.arg < π :=
    ⟨Complex.neg_pi_lt_arg w, lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.mem_slitPlane_iff_arg.1 hw).1⟩
  have h2 : (Complex.log w / 2).im = w.arg / 2 := by
    rw [show Complex.log w / 2 = ((1 / 2 : ℝ) : ℂ) * Complex.log w by push_cast; ring, Complex.im_ofReal_mul, Complex.log_im]; ring
  rw [h2]
  constructor <;> linarith [h1.1, h1.2]

theorem sq_im (z : ℂ) : (z ^ 2).im = 2 * z.re * z.im := by rw [sq, Complex.mul_im]; ring

theorem mem_slit {w : ℂ} (h : w ∈ Half (Ioi 0)) : w ∈ Complex.slitPlane := by
  rcases h with h | ⟨x, hx, rfl⟩
  · exact Or.inr (ne_of_gt h)
  · exact Or.inl (by simpa using hx)

variable {e : PlaneRay} {s ε : ℝ} {F : ℂ → ℂ}

/-- **The factor through the cover map on a half disc.** -/
theorem half_chart (hg : e.generated) (hε : 0 < ε) (hFd : DifferentiableOn ℂ F (halfDisk ε)) (hFc : ContinuousOn F (hdk ε))
    (hin : ∀ z ∈ halfDisk ε, pt (Complex.exp (F z)) ∈ e.domain s)
    (hout : ∀ x ∈ Ioo (-ε) ε, pt (Complex.exp (F (x : ℂ))) ∉ e.domain s) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (halfDisk ε) ∧ MapsTo g (halfDisk ε) H ∧ ContinuousOn g (hdk ε) ∧
      (∀ z ∈ hdk ε, Psi e s (g z) = F z ∧ Vis e s (g z)) ∧ ∀ x ∈ Ioo (-ε) ε, (g (x : ℂ)).im = 0 := by
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  set φ : ℂ → ℂ := fun w => ε * dq (rt w) with hφ
  set κ : ℂ → ℂ := fun z => qd (z / ε) ^ 2 with hκ
  have hnd : ∀ z ∈ hdk ε, ‖z / ε‖ < 1 := fun z hz => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le, div_lt_one hε]; exact hz.2
  have hdim : ∀ z : ℂ, (z / ε).im = z.im / ε := fun z => Complex.div_ofReal_im z ε
  -- the two maps
  have hφ1 : ∀ w ∈ Complex.slitPlane, ‖φ w‖ < ε ∧ ∃ c > 0, (φ w).im = c * w.im := fun w hw => by
    obtain ⟨h1, c, hc, h2⟩ := dq_parts (rt_re hw)
    refine ⟨?_, ε * (c / (2 * (rt w).re)), by have := rt_re hw; positivity, ?_⟩
    · rw [hφ]; simp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]; nlinarith
    · have h3 := rt_re hw
      have h4 : w.im = 2 * (rt w).re * (rt w).im := by rw [← sq_im, rt_sq (Complex.slitPlane_ne_zero hw)]
      rw [hφ]; simp only
      rw [Complex.im_ofReal_mul, h2, h4]
      field_simp
  have hφH : MapsTo φ H (halfDisk ε) := fun w hw => by
    obtain ⟨h1, c, hc, h2⟩ := hφ1 w (Or.inr (ne_of_gt hw))
    exact ⟨by show 0 < (φ w).im; rw [h2]; exact mul_pos hc hw, mem_ball_zero_iff.2 h1⟩
  have hφW : ∀ w ∈ Half (Ioi 0), φ w ∈ hdk ε := fun w hw => by
    obtain ⟨h1, c, hc, h2⟩ := hφ1 w (mem_slit hw)
    exact ⟨by rw [h2]; exact mul_nonneg hc.le (N29_7Fin.half_im hw), h1⟩
  have hφr : ∀ x ∈ Ioi (0 : ℝ), ∃ y ∈ Ioo (-ε) ε, φ x = ((y : ℝ) : ℂ) := fun x hx => by
    obtain ⟨h1, c, hc, h2⟩ := hφ1 x (mem_slit (half_of_W hx))
    rw [Complex.ofReal_im, mul_zero] at h2
    exact ⟨(φ x).re, abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1), Complex.ext rfl h2⟩
  have hφd : ∀ w ∈ Complex.slitPlane, DifferentiableAt ℂ φ w := fun w hw => by
    have h1 : rt w + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; have := rt_re hw; simp at *; linarith
    have h2 : DifferentiableAt ℂ rt w := ((Complex.differentiableAt_log hw).div_const 2).cexp
    exact ((h2.sub_const 1).div (h2.add_const 1) h1).const_mul _
  have hκH : MapsTo κ (halfDisk ε) H := fun z hz => by
    obtain ⟨h1, c, hc, h2⟩ := qd_parts (hnd z ⟨le_of_lt hz.1, mem_ball_zero_iff.1 hz.2⟩)
    show 0 < (qd (z / ε) ^ 2).im
    rw [sq_im, h2, hdim]
    have : 0 < z.im := hz.1
    positivity
  have hκW : ∀ x ∈ Ioo (-ε) ε, ∃ y ∈ Ioi (0 : ℝ), κ x = ((y : ℝ) : ℂ) := fun x hx => by
    obtain ⟨h1, c, hc, h2⟩ := qd_parts (hnd x ⟨by simp, by rw [Complex.norm_real]; exact abs_lt.2 hx⟩)
    rw [hdim, Complex.ofReal_im, zero_div, mul_zero] at h2
    refine ⟨(qd (x / ε)).re ^ 2, by have := h1; exact pow_pos this 2, ?_⟩
    have h3 : qd (x / ε) = (((qd (x / ε)).re : ℝ) : ℂ) := Complex.ext rfl h2
    rw [hκ]; simp only
    rw [Complex.ofReal_pow, ← h3]
  have hκh : ∀ z ∈ hdk ε, κ z ∈ Half (Ioi 0) := fun z hz => by
    rcases hdk_cases hz with h | ⟨x, hx, rfl⟩
    · exact half_of_H (hκH h)
    · obtain ⟨y, hy, h⟩ := hκW x hx
      rw [h]; exact half_of_W hy
  have hκd : ∀ z ∈ hdk ε, DifferentiableAt ℂ κ z := fun z hz => by
    have h1 := ne_one (hnd z hz)
    have h2 : DifferentiableAt ℂ (fun z : ℂ => z / ε) z := differentiableAt_id.div_const _
    exact (((h2.const_add 1).div (h2.const_sub 1) h1).pow 2)
  have hφκ : ∀ z ∈ hdk ε, φ (κ z) = z := fun z hz => by
    have h1 := (qd_parts (hnd z hz)).1
    have h2 := mem_slit (hκh z hz)
    have h3 : rt (κ z) = qd (z / ε) := by
      have h4 := rt_sq (Complex.slitPlane_ne_zero h2)
      have h5 : (rt (κ z) - qd (z / ε)) * (rt (κ z) + qd (z / ε)) = 0 := by
        have : rt (κ z) ^ 2 = qd (z / ε) ^ 2 := h4
        linear_combination this
      rcases mul_eq_zero.1 h5 with h | h
      · exact sub_eq_zero.1 h
      · have := congrArg Complex.re h
        have := rt_re h2
        simp at *; linarith
    show (ε : ℂ) * dq (rt (κ z)) = z
    rw [h3, dq_qd (hnd z hz)]; field_simp
  -- the chart on the half plane
  obtain ⟨g, hG⟩ := N29_7Fin.exists_chart (e := e) (s := s) (F := F ∘ φ) (W := Ioi 0) hg
    (hFd.comp (fun w hw => (hφd w (Or.inr (ne_of_gt hw))).differentiableWithinAt) hφH)
    (hFc.comp (fun w hw => (hφd w (mem_slit hw)).continuousAt.continuousWithinAt) hφW)
    (fun w hw => hin _ (hφH hw)) (fun x hx => by
      obtain ⟨y, hy, h⟩ := hφr x hx
      show pt (Complex.exp (F (φ x))) ∉ _
      rw [h]; exact hout y hy)
  refine ⟨g ∘ κ, hG.diff.comp (fun z hz => (hκd z ⟨le_of_lt hz.1, mem_ball_zero_iff.1 hz.2⟩).differentiableWithinAt) hκH,
    hG.maps.comp hκH, hG.cont.comp (fun z hz => (hκd z hz).continuousAt.continuousWithinAt) hκh, fun z hz => ⟨?_, hG.vis _ (hκh z hz)⟩,
    fun x hx => ?_⟩
  · have := hG.val _ (hκh z hz)
    simp only [Function.comp_apply] at this ⊢
    rw [this, hφκ z hz]
  · obtain ⟨y, hy, h⟩ := hκW x hx
    show (g (κ x)).im = 0
    rw [h]; exact hG.real y hy

end IGBlueprint.Lib.N27_6Fin
