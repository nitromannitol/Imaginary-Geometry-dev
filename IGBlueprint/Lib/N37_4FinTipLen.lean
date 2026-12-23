import IGBlueprint.Lib.N27_1FinLaunch
import IGBlueprint.Lib.N28_2P5Nest

/-!
# Node 37.4: a map of the half plane onto a lens

`lens t`: for `1/2 < t < 1` a map of the half plane onto the lens over `(-1, 1)` which is real on `(-1, 1)`. `lens_chart`: it is a chart
at the origin on the ball of radius `1`. `lens_cap`: its values lie in a circle cap with the base `[-1, 1]`. `exists_lens`: a compact subset of
the half plane with the interval `(-1, 1)` is the image of a compact set of the same kind if `t` is near `1`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (CapChart hat kcap closure_kcap FlatAt exists_flat_ext hat_up)

/-- The half plane with the interval `(-1, 1)`. -/
def Hi : Set ℂ := {z | 0 < z.im ∨ (z.im = 0 ∧ |z.re| < 1)}

def sq (z : ℂ) : ℂ := (1 + z) / (1 - z)
def us (w : ℂ) : ℂ := (w - 1) / (w + 1)
def lens (t : ℝ) (z : ℂ) : ℂ := us (sq z ^ (t : ℂ))

variable {z w : ℂ} {t : ℝ}

theorem hi_one (hz : z ∈ Hi) : 1 - z ≠ 0 := by
  intro h
  have h1 : z = 1 := (sub_eq_zero.1 h).symm
  subst h1
  rcases hz with h2 | ⟨-, h2⟩
  · simp at h2
  · simp at h2

theorem hi_neg (hz : z ∈ Hi) : 1 + z ≠ 0 := by
  intro h
  have h1 : z = -1 := by linear_combination h
  subst h1
  rcases hz with h2 | ⟨-, h2⟩
  · simp at h2
  · simp at h2

theorem sq_re (z : ℂ) : (sq z).re = (1 - z.re ^ 2 - z.im ^ 2) / Complex.normSq (1 - z) := by
  unfold sq
  rw [Complex.div_re]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im]
  ring

theorem sq_im (z : ℂ) : (sq z).im = 2 * z.im / Complex.normSq (1 - z) := by
  unfold sq
  rw [Complex.div_im]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im]
  ring

theorem us_im (w : ℂ) : (us w).im = 2 * w.im / Complex.normSq (w + 1) := by
  unfold us
  rw [Complex.div_im]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im]
  ring

theorem sq_ne (hz : z ∈ Hi) : sq z ≠ 0 := div_ne_zero (hi_neg hz) (hi_one hz)

/-- The points `0 ≤ im`, off the negative axis. -/
def Sl : Set ℂ := {w | 0 < w.im ∨ (w.im = 0 ∧ 0 < w.re)}

theorem sq_mem (hz : z ∈ Hi) : sq z ∈ Sl := by
  have h0 : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 (hi_one hz)
  rcases hz with h | ⟨h1, h2⟩
  · left; rw [sq_im]; positivity
  · right
    refine ⟨by rw [sq_im, h1]; simp, ?_⟩
    rw [sq_re, h1]
    have := (sq_lt_one_iff_abs_lt_one z.re).2 h2
    exact div_pos (by nlinarith) h0

theorem sl_slit (hw : w ∈ Sl) : w ∈ Complex.slitPlane := by
  rcases hw with h | h
  · exact Complex.mem_slitPlane_iff.2 (Or.inr h.ne')
  · exact Complex.mem_slitPlane_iff.2 (Or.inl h.2)

theorem sl_arg (hw : w ∈ Sl) : w.arg ∈ Ico 0 π := by
  have h0 : 0 ≤ w.im := by rcases hw with h | h; exacts [h.le, h.1.ge]
  refine ⟨Complex.arg_nonneg_iff.2 h0, lt_of_le_of_ne (Complex.arg_le_pi _) fun h => ?_⟩
  exact Complex.slitPlane_arg_ne_pi (sl_slit hw) h

theorem sl_of (h0 : w ≠ 0) (h : w.arg ∈ Ico 0 π) : w ∈ Sl := by
  have h1 : 0 ≤ w.im := Complex.arg_nonneg_iff.1 h.1
  rcases h1.eq_or_lt with h2 | h2
  · right
    refine ⟨h2.symm, ?_⟩
    by_contra h3
    have h4 : w.re < 0 := lt_of_le_of_ne (not_lt.1 h3) fun h5 => h0 (Complex.ext h5 h2.symm)
    exact h.2.ne (Complex.arg_eq_pi_iff.2 ⟨h4, h2.symm⟩)
  · exact Or.inl h2

theorem sl_add (hw : w ∈ Sl) : w + 1 ≠ 0 := by
  intro h
  have h1 : w = -1 := by linear_combination h
  subst h1
  rcases hw with h2 | ⟨-, h2⟩ <;> norm_num at h2

theorem us_mem (hw : w ∈ Sl) : us w ∈ Hi := by
  have h0 : 0 < Complex.normSq (w + 1) := Complex.normSq_pos.2 (sl_add hw)
  rcases hw with h | ⟨h1, h2⟩
  · left; rw [us_im]; positivity
  · right
    refine ⟨by rw [us_im, h1]; simp, ?_⟩
    have h3 : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h1)
    have h4 : (us w).re = (w.re - 1) / (w.re + 1) := by
      conv_lhs => rw [h3]
      unfold us
      rw [show ((w.re : ℂ) - 1) / ((w.re : ℂ) + 1) = (((w.re - 1) / (w.re + 1) : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_re _
    rw [h4, abs_lt]
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_one (by linarith)]; linarith

theorem sq_us (hw : w + 1 ≠ 0) : sq (us w) = w := by
  unfold sq us
  have h2 : (1 : ℂ) - (w - 1) / (w + 1) ≠ 0 := by
    rw [one_sub_div hw]
    refine div_ne_zero ?_ hw
    norm_num
  rw [div_eq_iff h2]
  field_simp
  ring

theorem us_sq (hz : 1 - z ≠ 0) : us (sq z) = z := by
  unfold sq us
  have h2 : (1 + z) / (1 - z) + 1 ≠ 0 := by
    rw [div_add_one hz]
    refine div_ne_zero ?_ hz
    norm_num
  rw [div_eq_iff h2]
  field_simp
  ring

theorem pow_arg (hw : w ∈ Sl) (h0 : 0 < t) (h : t * w.arg < π) : (w ^ (t : ℂ)).arg = t * w.arg := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero (sl_slit hw)
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.arg_exp]
  have e : (Complex.log w * (t : ℂ)).im = t * w.arg := by
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.log_im]; ring
  rw [e, (toIocMod_eq_self _).2]
  have := mul_nonneg h0.le (sl_arg hw).1
  exact ⟨by linarith [Real.pi_pos], by linarith⟩

theorem pow_mem (hw : w ∈ Sl) (h0 : 0 < t) (h : t * w.arg < π) : w ^ (t : ℂ) ∈ Sl := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero (sl_slit hw)
  refine sl_of (by rw [Complex.cpow_def_of_ne_zero hw0]; exact Complex.exp_ne_zero _) ?_
  rw [pow_arg hw h0 h]
  exact ⟨mul_nonneg h0.le (sl_arg hw).1, h⟩

theorem lens_mem (hz : z ∈ Hi) (h0 : 0 < t) (h : t * (sq z).arg < π) : lens t z ∈ Hi := us_mem (pow_mem (sq_mem hz) h0 h)

theorem sq_lens (hz : z ∈ Hi) (h0 : 0 < t) (h : t * (sq z).arg < π) : sq (lens t z) = sq z ^ (t : ℂ) :=
  sq_us (sl_add (pow_mem (sq_mem hz) h0 h))

/-- **The inverse of a lens map.** -/
theorem lens_lens {t' : ℝ} (hz : z ∈ Hi) (h0 : 0 < t) (ht : t * t' = 1) (h : t * (sq z).arg < π) : lens t' (lens t z) = z := by
  show us (sq (lens t z) ^ (t' : ℂ)) = z
  rw [sq_lens hz h0 h]
  have e : (Complex.log (sq z) * (t : ℂ)).im = t * (sq z).arg := by
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.log_im]; ring
  have h1 := mul_nonneg h0.le (sl_arg (sq_mem hz)).1
  rw [← Complex.cpow_mul (t' : ℂ) (by rw [e]; linarith [Real.pi_pos]) (by rw [e]; exact h.le),
    show (t : ℂ) * (t' : ℂ) = 1 by exact_mod_cast ht, Complex.cpow_one, us_sq (hi_one hz)]

theorem small_arg (hz : z ∈ Hi) (h0 : 0 < t) (h1 : t ≤ 1) : t * (sq z).arg < π := by
  have h2 := (sl_arg (sq_mem hz))
  nlinarith [h2.1, h2.2]


/-! ### The chart -/

theorem cont_sq (hz : z ∈ Hi) : ContinuousAt sq z :=
  ContinuousAt.div (by fun_prop) (by fun_prop) (hi_one hz)

theorem cont_lens (hz : z ∈ Hi) (h0 : 0 < t) (h : t * (sq z).arg < π) : ContinuousAt (lens t) z := by
  have h1 : ContinuousAt (fun z => sq z ^ (t : ℂ)) z := (cont_sq hz).cpow continuousAt_const (sl_slit (sq_mem hz))
  exact ContinuousAt.div (h1.sub continuousAt_const) (h1.add continuousAt_const) (sl_add (pow_mem (sq_mem hz) h0 h))

theorem hi_of_up (hz : 0 < z.im) : z ∈ Hi := Or.inl hz

theorem lens_up (hz : 0 < z.im) (h0 : 0 < t) (h1 : t ≤ 1) : 0 < (lens t z).im := by
  have hz' := hi_of_up hz
  have h := small_arg hz' h0 h1
  have h2 := pow_mem (sq_mem hz') h0 h
  have h3 : 0 < (sq z).im := by
    rw [sq_im]
    have : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 (hi_one hz')
    positivity
  have h4 : 0 < (sq z).arg := lt_of_le_of_ne (sl_arg (sq_mem hz')).1 fun h5 => by
    have := Complex.arg_eq_zero_iff.1 h5.symm
    exact h3.ne' this.2
  have h5 : 0 < (sq z ^ (t : ℂ)).im := by
    rcases h2 with h5 | h5
    · exact h5
    · have h6 := pow_arg (sq_mem hz') h0 h
      rw [Complex.arg_eq_zero_iff.2 ⟨h5.2.le, h5.1⟩] at h6
      exact absurd h6 (mul_pos h0 h4).ne
  show 0 < (us _).im
  rw [us_im]
  have : 0 < Complex.normSq (sq z ^ (t : ℂ) + 1) := Complex.normSq_pos.2 (sl_add h2)
  positivity

theorem lens_real {x : ℝ} (hx : |x| < 1) (h0 : 0 < t) (h1 : t ≤ 1) : (lens t x).im = 0 := by
  have hz : (x : ℂ) ∈ Hi := Or.inr ⟨Complex.ofReal_im x, by simpa using hx⟩
  have h3 : (sq (x : ℂ)).im = 0 := by rw [sq_im]; simp
  have h4 : 0 ≤ (sq (x : ℂ)).re := by
    rcases sq_mem hz with h | h
    · exact absurd h3 h.ne'
    · exact h.2.le
  have h5 : (sq (x : ℂ)) = (((sq (x : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h3)
  show (us _).im = 0
  rw [us_im, h5, ← Complex.ofReal_cpow h4, Complex.ofReal_im]
  simp

theorem lens_inj (h0 : 0 < t) (h1 : t ≤ 1) : InjOn (lens t) Hi := fun z hz w hw h => by
  have h2 : t * t⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  rw [← lens_lens hz h0 h2 (small_arg hz h0 h1), h, lens_lens hw h0 h2 (small_arg hw h0 h1)]

theorem ball_re (hz : z ∈ ball (0 : ℂ) 1) : 0 < (sq z).re := by
  have h1 : z.re ^ 2 + z.im ^ 2 < 1 := by
    have h2 : ‖z‖ < 1 := by simpa using hz
    have h3 : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    rw [Complex.normSq_apply] at h3; nlinarith
  rw [sq_re]
  refine div_pos (by linarith) (Complex.normSq_pos.2 fun h => ?_)
  have h2 : z = 1 := (sub_eq_zero.1 h).symm
  subst h2; norm_num at h1

theorem pow_re (hw : 0 < w.re) (h0 : 0 < t) (h1 : t ≤ 1) : 0 < (w ^ (t : ℂ)).re := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have e : (Complex.log w * (t : ℂ)).im = t * w.arg := by
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.log_im]; ring
  rw [e]
  have h3 := abs_lt.1 h2
  constructor <;> nlinarith [h3.1, h3.2, Real.pi_pos]

theorem us_ball (hw : 0 < w.re) : us w ∈ ball (0 : ℂ) 1 := by
  have h1 : w + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this; linarith
  rw [mem_ball_zero_iff]
  unfold us
  rw [norm_div, div_lt_one (norm_pos_iff.2 h1), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.add_re, Complex.add_im]
  nlinarith

theorem lens_ball (h0 : 0 < t) (h1 : t ≤ 1) : MapsTo (lens t) (ball 0 1) (ball 0 1) := fun _ hz => us_ball (pow_re (ball_re hz) h0 h1)

theorem lens_diff_ball (h0 : 0 < t) (h1 : t ≤ 1) : DifferentiableOn ℂ (lens t) (ball 0 1) := by
  intro z hz
  have h2 := ball_re hz
  have hz1 : 1 - z ≠ 0 := fun h => by
    have h3 : z = 1 := (sub_eq_zero.1 h).symm
    subst h3; simp at hz
  have h3 : DifferentiableAt ℂ sq z := DifferentiableAt.div (by fun_prop) (by fun_prop) hz1
  have h4 : DifferentiableAt ℂ (fun z => sq z ^ (t : ℂ)) z := h3.cpow_const (Complex.mem_slitPlane_iff.2 (Or.inl h2))
  have h5 : sq z ^ (t : ℂ) + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    have h6 := pow_re h2 h0 h1
    simp at this; linarith
  exact (DifferentiableAt.div (h4.sub_const _) (h4.add_const _) h5).differentiableWithinAt

theorem lens_diff (h0 : 0 < t) (h1 : t ≤ 1) : DifferentiableOn ℂ (lens t) H := by
  intro z hz
  have hz' : z ∈ Hi := hi_of_up hz
  have h3 : DifferentiableAt ℂ sq z := DifferentiableAt.div (by fun_prop) (by fun_prop) (hi_one hz')
  have h4 : DifferentiableAt ℂ (fun z => sq z ^ (t : ℂ)) z := h3.cpow_const (sl_slit (sq_mem hz'))
  exact (DifferentiableAt.div (h4.sub_const _) (h4.add_const _) (sl_add (pow_mem (sq_mem hz') h0 (small_arg hz' h0 h1)))).differentiableWithinAt

theorem flat_congr {G F : ℂ → ℂ} {x r : ℝ} (h : FlatAt G x r) (he : EqOn F G (ball (x : ℂ) r)) : FlatAt F x r := by
  refine ⟨h.diff.congr he, h.inj.congr he.symm, fun z hz h1 => ?_, fun z hz h1 => ?_, fun z hz h1 => ?_, fun s hs => ?_⟩
  · rw [he hz]; exact h.up z hz h1
  · rw [he hz]; exact h.real z hz h1
  · rw [he hz]; exact h.down z hz h1
  · rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds hs) he).deriv_eq]; exact h.pos s hs

/-- **The lens map is a chart.** -/
theorem lens_chart (h0 : 0 < t) (h1 : t ≤ 1) : CapChart (lens t) 1 (lens t) := by
  have hm : MapsTo (lens t) H H := fun z hz => lens_up hz h0 h1
  have hi : InjOn (lens t) H := (lens_inj h0 h1).mono fun z hz => hi_of_up hz
  have hr : ∀ s : ℝ, (s : ℂ) ∈ ball ((0 : ℝ) : ℂ) 1 → |s| < 1 := fun s hs => by simpa using hs
  obtain ⟨G, hG, hGe⟩ := exists_flat_ext (φ := lens t) (x := 0) one_pos ((lens_diff h0 h1).mono inter_subset_left)
    (hi.mono inter_subset_left) (hm.mono_left inter_subset_left) fun s hs => by
      have hsi : (s : ℂ) ∈ Hi := Or.inr ⟨Complex.ofReal_im s, by simpa using hr s hs⟩
      have h2 := (Complex.continuous_im.continuousAt.comp (cont_lens hsi h0 (small_arg hsi h0 h1))).tendsto
      simp only [Function.comp, lens_real (hr s hs) h0 h1] at h2
      exact h2.mono_left nhdsWithin_le_nhds
  have hb : ball ((0 : ℝ) : ℂ) 1 = ball (0 : ℂ) 1 := by rw [Complex.ofReal_zero]
  have he : EqOn (lens t) G (ball ((0 : ℝ) : ℂ) 1) := by
    rw [hb] at hGe ⊢
    have hd := hG.diff
    rw [hb] at hd
    have hp : (Complex.I / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_I]; norm_num
    have hp' : (Complex.I / 2 : ℂ) ∈ H := by show 0 < (Complex.I / 2 : ℂ).im; simp
    refine ((lens_diff_ball h0 h1).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq (hd.analyticOnNhd isOpen_ball)
      (convex_ball _ _).isPreconnected hp ?_
    exact eventuallyEq_of_mem ((QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds ⟨hp', hp⟩) hGe.symm
  refine ⟨one_pos, lens_diff h0 h1, hi, hm, flat_congr hG he, ?_, fun _ _ => rfl⟩
  show us (sq 0 ^ (t : ℂ)) = 0
  unfold sq us
  simp

/-! ### The image -/

/-- The height of the cap which contains the values. -/
def lh (t : ℝ) : ℝ := -(Real.cos (t * π) / Real.sin (t * π))

theorem lh_pos (h0 : 1 / 2 < t) (h1 : t < 1) : 0 < lh t := by
  have hs : 0 < Real.sin (t * π) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hc : Real.cos (t * π) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  unfold lh
  rw [← neg_div]
  exact div_pos (by linarith) hs

/-- **The values lie in a circle cap.** -/
theorem lens_cap (h0 : 1 / 2 < t) (h1 : t < 1) (hz : z ∈ Hi) : lens t z ∈ closure (kcap (lh t) 1) := by
  have ht : 0 < t := by linarith
  have hs : 0 < Real.sin (t * π) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsm := small_arg hz ht h1.le
  have hm := lens_mem hz ht hsm
  set ζ := lens t z with hζ
  have e1 : (sq ζ).arg = t * (sq z).arg := by rw [hζ, sq_lens hz ht hsm, pow_arg (sq_mem hz) ht hsm]
  have h2 := sl_arg (sq_mem hz)
  have h3 : 0 ≤ Real.sin (t * π - (sq ζ).arg) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_ <;> rw [e1] <;> nlinarith [h2.1, h2.2, Real.pi_pos, mul_nonneg ht.le h2.1]
  rw [Real.sin_sub] at h3
  have h4 := mul_nonneg (norm_nonneg (sq ζ)) h3
  have h5 : ‖sq ζ‖ * Real.cos (sq ζ).arg = (sq ζ).re := Complex.norm_mul_cos_arg _
  have h6 : ‖sq ζ‖ * Real.sin (sq ζ).arg = (sq ζ).im := Complex.norm_mul_sin_arg _
  have hn : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.2 (hi_one hm)
  have h7 : 0 ≤ Real.sin (t * π) * (sq ζ).re - Real.cos (t * π) * (sq ζ).im := by rw [← h5, ← h6]; linarith
  rw [sq_re, sq_im] at h7
  have h8 : 0 ≤ Real.sin (t * π) * (1 - ζ.re ^ 2 - ζ.im ^ 2) - Real.cos (t * π) * (2 * ζ.im) := by
    rw [show Real.sin (t * π) * ((1 - ζ.re ^ 2 - ζ.im ^ 2) / Complex.normSq (1 - ζ)) - Real.cos (t * π) * (2 * ζ.im / Complex.normSq (1 - ζ)) =
      (Real.sin (t * π) * (1 - ζ.re ^ 2 - ζ.im ^ 2) - Real.cos (t * π) * (2 * ζ.im)) / Complex.normSq (1 - ζ) by ring] at h7
    by_contra h9
    exact absurd h7 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h9) hn))
  rw [closure_kcap (lh_pos h0 h1) one_pos]
  refine ⟨by rcases hm with h | h; exacts [h.le, h.1.ge], ?_⟩
  have h9 : lh t * Real.sin (t * π) = -Real.cos (t * π) := by unfold lh; field_simp
  have h10 : Real.sin (t * π) * (ζ.re ^ 2 + ζ.im ^ 2 - 2 * lh t * ζ.im) ≤ Real.sin (t * π) * 1 ^ 2 := by
    rw [show Real.sin (t * π) * (ζ.re ^ 2 + ζ.im ^ 2 - 2 * lh t * ζ.im) = Real.sin (t * π) * (ζ.re ^ 2 + ζ.im ^ 2) - 2 * (lh t * Real.sin (t * π)) * ζ.im by ring, h9]
    linarith
  exact le_of_mul_le_mul_left h10 hs

/-- **A compact set in the image.** -/
theorem exists_lens {Q : Set ℂ} (hQ : IsCompact Q) (hQi : Q ⊆ Hi) : ∃ t : ℚ, 1 / 2 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ ∃ Q' : Set ℂ, IsCompact Q' ∧ Q' ⊆ Hi ∧
    Q ⊆ lens t '' Q' := by
  obtain ⟨m, hm, hmQ⟩ : ∃ m < π, ∀ z ∈ Q, (sq z).arg ≤ m := by
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, Real.pi_pos, fun z hz => hz.elim⟩
    · obtain ⟨z, hz, h⟩ := hQ.exists_isMaxOn hne (f := fun z => (sq z).arg) fun z hz =>
        ((Complex.continuousAt_arg (sl_slit (sq_mem (hQi hz)))).comp (cont_sq (hQi hz))).continuousWithinAt
      exact ⟨_, (sl_arg (sq_mem (hQi hz))).2, fun w hw => h hw⟩
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show max (1 / 2) (m / π) < 1 from max_lt (by norm_num) ((div_lt_one Real.pi_pos).2 hm))
  have h1 : 1 / 2 < (t : ℝ) := (le_max_left _ _).trans_lt ht1
  have h2 : m / π < t := (le_max_right _ _).trans_lt ht1
  have h0 : 0 < (t : ℝ) := by linarith
  have h0' : 0 < (t : ℝ)⁻¹ := inv_pos.2 h0
  have hsm : ∀ z ∈ Q, (t : ℝ)⁻¹ * (sq z).arg < π := fun z hz => by
    rw [inv_mul_lt_iff₀ h0]
    exact (hmQ z hz).trans_lt ((div_lt_iff₀ Real.pi_pos).1 h2)
  refine ⟨t, h1, ht2, lens (t : ℝ)⁻¹ '' Q, hQ.image_of_continuousOn fun z hz =>
    (cont_lens (hQi hz) h0' (hsm z hz)).continuousWithinAt, ?_, fun z hz => ⟨_, mem_image_of_mem _ hz, ?_⟩⟩
  · rintro - ⟨z, hz, rfl⟩
    exact lens_mem (hQi hz) h0' (hsm z hz)
  · exact lens_lens (hQi hz) h0' (inv_mul_cancel₀ h0.ne') (hsm z hz)

end IGBlueprint.Lib.N37_4Fin
