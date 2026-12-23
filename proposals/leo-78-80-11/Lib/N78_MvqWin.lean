import IGBlueprint.Lib.N14_1FinTrcFwdJou
import IGBlueprint.Lib.N78_MvaRef

/-!
# Node 78.1, `CornerStep`: a chart of a small half disc

`exists_window`: a univalent map of the half-plane into the half disc of radius `ρ` at the real point `y`, which sends `(0, 2)` increasingly into the diameter
and `1` to `y`: `y + ρ (√w - 1) / (√w + 1)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N14_1FinTrcFwd

/-- The map of the quarter plane onto the half disc. -/
def qd (z : ℂ) : ℂ := (z - 1) / (z + 1)

theorem qd_im {z : ℂ} (hz : z + 1 ≠ 0) : (qd z).im = 2 * z.im / Complex.normSq (z + 1) := by
  unfold qd
  have := (Complex.normSq_pos.2 hz).ne'
  rw [Complex.div_im]
  simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.sub_re, Complex.add_re, Complex.one_re, sub_zero, add_zero]
  field_simp; ring

theorem qd_norm {z : ℂ} (hz : 0 < z.re) : ‖qd z‖ < 1 := by
  have h1 : z + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  unfold qd
  rw [norm_div, div_lt_one (norm_pos_iff.2 h1)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.sub_re, Complex.add_re, Complex.one_re, sub_zero, add_zero]
  nlinarith

theorem rt_pos {z : ℂ} (hz : 0 < z.im) : 0 < (rt z).re ∧ 0 < (rt z).im := by
  obtain ⟨h1, h2⟩ := rt_quad hz.le
  have h3 := congrArg Complex.im (rt_sq z)
  rw [pow_two, Complex.mul_im] at h3
  constructor
  · rcases h1.eq_or_lt with h | h
    · rw [← h] at h3; simp at h3; linarith
    · exact h
  · rcases h2.eq_or_lt with h | h
    · rw [← h] at h3; simp at h3; linarith
    · exact h

theorem rt_real {x : ℝ} (hx : 0 ≤ x) : rt x = ((√x : ℝ) : ℂ) := by
  unfold rt
  rw [show (((2 : ℕ) : ℂ)⁻¹) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; norm_num, ← Complex.ofReal_cpow hx, Real.sqrt_eq_rpow]

theorem exists_window (y : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ e : ℂ → ℂ, DifferentiableOn ℂ e H ∧ InjOn e H ∧ MapsTo e H (H ∩ ball (y : ℂ) ρ) ∧
    ContinuousOn e (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo 0 2) ∧ ∃ m : ℝ → ℝ, StrictMonoOn m (Ioo 0 2) ∧ ContinuousOn m (Ioo 0 2) ∧ m 1 = y ∧
      ∀ x ∈ Ioo (0 : ℝ) 2, e x = ((m x : ℝ) : ℂ) ∧ m x ∈ Ioo (y - ρ) (y + ρ) := by
  have hne : ∀ z : ℂ, 0 ≤ z.im → rt z + 1 ≠ 0 := fun z hz h => by
    have := congrArg Complex.re h
    have h2 := (rt_quad hz).1
    simp at this; linarith
  have hrc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hH : ∀ z ∈ H, 0 < z.im := fun z hz => hz
  refine ⟨fun w => y + ρ * qd (rt w), ?_, ?_, ?_, ?_, fun x => y + ρ * ((√x - 1) / (√x + 1)), ?_, ?_, by simp, ?_⟩
  · intro z hz
    unfold qd
    have h1 := rt_diff (hH z hz)
    exact ((differentiableAt_const _).add ((differentiableAt_const _).mul
      ((h1.sub_const 1).div (h1.add_const 1) (hne z (hH z hz).le)))).differentiableWithinAt
  · intro z hz z' hz' he
    have h1 : qd (rt z) = qd (rt z') := mul_left_cancel₀ hrc (add_left_cancel he)
    unfold qd at h1
    rw [div_eq_div_iff (hne z (hH z hz).le) (hne z' (hH z' hz').le)] at h1
    have h2 : rt z = rt z' := by linear_combination h1 / 2
    rw [← rt_sq z, h2, rt_sq]
  · intro z hz
    obtain ⟨h1, h2⟩ := rt_pos (hH z hz)
    have h3 := hne z (hH z hz).le
    constructor
    · show 0 < ((y : ℂ) + ρ * qd (rt z)).im
      rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, qd_im h3]
      have := Complex.normSq_pos.2 h3
      positivity
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      exact mul_lt_of_lt_one_right hρ (qd_norm h1)
  · have hs : H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo 0 2 ⊆ {z : ℂ | 0 ≤ z.im} := by
      rintro z (hz | ⟨x, -, rfl⟩)
      · exact (hH z hz).le
      · simp
    have h1 := rt_cont.mono hs
    unfold qd
    exact continuousOn_const.add (continuousOn_const.mul ((h1.sub continuousOn_const).div (h1.add continuousOn_const) fun z hz => hne z (hs hz)))
  · intro x hx x' hx' h
    have h1 := Real.sqrt_lt_sqrt hx.1.le h
    have h2 := Real.sqrt_nonneg x
    have h3 : (√x - 1) / (√x + 1) < (√x' - 1) / (√x' + 1) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    show y + ρ * _ < y + ρ * _
    linarith [mul_lt_mul_of_pos_left h3 hρ]
  · exact (continuous_const.add (continuous_const.mul ((Real.continuous_sqrt.sub continuous_const).div (Real.continuous_sqrt.add continuous_const)
      fun x => (by have := Real.sqrt_nonneg x; linarith : (0 : ℝ) < √x + 1).ne'))).continuousOn
  · intro x hx
    have h2 := Real.sqrt_pos.2 hx.1
    refine ⟨by show (y : ℂ) + ρ * qd (rt x) = _; rw [rt_real hx.1.le]; unfold qd; push_cast; rfl, ?_⟩
    have h3 : |(√x - 1) / (√x + 1)| < 1 := by
      rw [abs_div, abs_of_pos (show 0 < √x + 1 by linarith), div_lt_one (by linarith), abs_lt]
      constructor <;> linarith
    have h4 := abs_lt.1 h3
    constructor
    · nlinarith [h4.1]
    · nlinarith [h4.2]

end IGBlueprint.Lib.N78_Mvq
