import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Node 50.2, step `LastStep`: an explicit map of the half-plane onto a small region at a boundary point

`bmp x₀ δ`: the half-plane is mapped injectively into the half-disk of radius `δ` at the real point `x₀`; the positive half-line goes onto the interval
of radius `δ` by a smooth increasing function.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

/-- The square root of the closed upper half-plane. -/
def sq (z : ℂ) : ℂ := Complex.exp (π / 4 * Complex.I) * (-Complex.I * z) ^ (1 / 2 : ℂ)

theorem mI_re (z : ℂ) : (-Complex.I * z).re = z.im := by simp

theorem sq_sq (z : ℂ) : sq z ^ 2 = z := by
  unfold sq
  rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.cpow_nat_mul]
  have h1 : ((2 : ℕ) : ℂ) * (π / 4 * Complex.I) = π / 2 * Complex.I := by push_cast; ring
  have h2 : ((2 : ℕ) : ℂ) * (1 / 2) = 1 := by norm_num
  rw [h1, h2, Complex.exp_pi_div_two_mul_I, Complex.cpow_one]
  linear_combination -z * Complex.I_sq

theorem sq_cont : ContinuousOn sq {z | 0 ≤ z.im} := by
  intro z hz
  have h1 : ContinuousAt (fun w : ℂ => w ^ (1 / 2 : ℂ)) (-Complex.I * z) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by rw [mI_re]; exact hz)) (by norm_num)
  exact (continuousAt_const.mul (ContinuousAt.comp (f := fun w : ℂ => -Complex.I * w) h1 (by fun_prop))).continuousWithinAt

theorem sq_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ sq z := by
  have h1 : -Complex.I * z ∈ Complex.slitPlane := Or.inl (by rw [mI_re]; exact hz)
  exact (((differentiableAt_id.const_mul (-Complex.I)).cpow_const (c := (1 / 2 : ℂ)) h1)).const_mul _

theorem sq_zero : sq 0 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (sq_sq 0)

theorem sq_re {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (sq z).re := by
  rcases eq_or_ne z 0 with rfl | h0
  · rw [sq_zero]; exact le_rfl
  have h1 : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) h0
  have h2 := Complex.abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (-Complex.I * z).re by rw [mI_re]; exact hz)
  have h3 : sq z = ((‖-Complex.I * z‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (((π / 4 + (-Complex.I * z).arg / 2 : ℝ) : ℂ) * Complex.I) := by
    unfold sq
    rw [Complex.cpow_def_of_ne_zero h1, ← Complex.exp_add, Real.rpow_def_of_pos (norm_pos_iff.2 h1), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have : Complex.log (-Complex.I * z) = Real.log ‖-Complex.I * z‖ + (-Complex.I * z).arg * Complex.I := rfl
    rw [this]; push_cast; ring
  rw [h3, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have h4 := abs_le.1 h2
  exact mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩)

theorem sq_pos {z : ℂ} (hz : 0 < z.im) : 0 < (sq z).re ∧ 0 < (sq z).im := by
  have h1 := sq_re hz.le
  have h2 : 2 * (sq z).re * (sq z).im = z.im := by
    conv_rhs => rw [← sq_sq z]
    rw [pow_two, Complex.mul_im]; ring
  have h3 : 0 < (sq z).re := lt_of_le_of_ne h1 fun h => by rw [← h] at h2; linarith
  exact ⟨h3, by by_contra hn; nlinarith [not_lt.1 hn, mul_nonneg h1 (neg_nonneg.2 (not_lt.1 hn))]⟩

theorem sq_real {x : ℝ} (hx : 0 ≤ x) : sq x = (Real.sqrt x : ℝ) := by
  have h1 : (sq x - (Real.sqrt x : ℝ)) * (sq x + (Real.sqrt x : ℝ)) = 0 := by
    have h2 : ((Real.sqrt x : ℝ) : ℂ) ^ 2 = x := by rw [← Complex.ofReal_pow, Real.sq_sqrt hx]
    linear_combination sq_sq x - h2
  rcases mul_eq_zero.1 h1 with h | h
  · exact sub_eq_zero.1 h
  · have h3 := sq_re (z := x) (by simp)
    have h4 : sq x = -((Real.sqrt x : ℝ) : ℂ) := eq_neg_of_add_eq_zero_left h
    rw [h4] at h3
    have h5 : Real.sqrt x = 0 := le_antisymm (by simpa using h3) (Real.sqrt_nonneg x)
    rw [h4, h5]; simp

theorem sq_norm (z : ℂ) : ‖sq z‖ = Real.sqrt ‖z‖ := by
  rw [← sq_sq z, norm_pow, Real.sqrt_sq (norm_nonneg _), sq_sq]

/-- The map onto the small region. -/
def bmp (x₀ δ : ℝ) (z : ℂ) : ℂ := x₀ + δ - 2 * δ / (sq z + 1)

variable {x₀ δ : ℝ} {z w : ℂ}

theorem sq1 (hz : 0 ≤ z.im) : sq z + 1 ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  have := sq_re hz
  simp at h1; linarith

theorem bmp_cont : ContinuousOn (bmp x₀ δ) {z | 0 ≤ z.im} :=
  continuousOn_const.sub (continuousOn_const.div (sq_cont.add continuousOn_const) fun _ hz => sq1 hz)

theorem bmp_diff (hz : 0 < z.im) : DifferentiableAt ℂ (bmp x₀ δ) z :=
  (differentiableAt_const _).sub ((differentiableAt_const _).div ((sq_diff hz).add_const _) (sq1 hz.le))

theorem bmp_inj (hδ : 0 < δ) (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) (h : bmp x₀ δ z = bmp x₀ δ w) : z = w := by
  have h1 : (2 * δ : ℂ) / (sq z + 1) = 2 * δ / (sq w + 1) := by unfold bmp at h; linear_combination -h
  have h2 : (2 * δ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hδ.ne')
  have h3 := (div_eq_div_iff (sq1 hz) (sq1 hw)).1 h1
  rw [← sq_sq z, ← sq_sq w, add_right_cancel (mul_left_cancel₀ h2 h3).symm]

theorem bmp_im (hδ : 0 < δ) (hz : 0 < z.im) : 0 < (bmp x₀ δ z).im := by
  have h1 := (sq_pos hz).2
  have h2 : (bmp x₀ δ z).im = 2 * δ * (sq z).im / Complex.normSq (sq z + 1) := by
    unfold bmp
    rw [show (2 * δ : ℂ) = ((2 * δ : ℝ) : ℂ) by push_cast; rfl, div_eq_mul_inv]
    simp [Complex.inv_im]; ring
  rw [h2]
  exact div_pos (by positivity) (Complex.normSq_pos.2 (sq1 hz.le))

theorem bmp_near (hδ : 0 < δ) (hz : 0 ≤ z.im) : ‖bmp x₀ δ z - x₀‖ ≤ δ := by
  have h1 : bmp x₀ δ z - x₀ = δ * ((sq z - 1) / (sq z + 1)) := by
    have := sq1 hz
    unfold bmp; field_simp; ring
  have h2 : ‖sq z - 1‖ ≤ ‖sq z + 1‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have := sq_re hz
    simp; nlinarith
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, norm_div]
  exact mul_le_of_le_one_right hδ.le (div_le_one_of_le₀ h2 (norm_nonneg _))

/-- The boundary values. -/
def bre (x₀ δ y : ℝ) : ℝ := x₀ + δ - 2 * δ / (Real.sqrt y + 1)

theorem bmp_real {y : ℝ} (hy : 0 ≤ y) : bmp x₀ δ y = (bre x₀ δ y : ℝ) := by
  unfold bmp bre; rw [sq_real hy]; push_cast; ring

theorem bre_diff {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ (bre x₀ δ) y := by
  have h1 : Real.sqrt y + 1 ≠ 0 := by positivity
  exact (differentiableAt_const _).sub ((differentiableAt_const _).div ((Real.hasDerivAt_sqrt hy.ne').differentiableAt.add_const _) h1)

theorem bre_surj (hδ : 0 < δ) {x : ℝ} (hx : x ∈ Ioo (x₀ - δ) (x₀ + δ)) : ∃ y > 0, bre x₀ δ y = x := by
  have h1 : 0 < x₀ + δ - x := by linarith [hx.2]
  have h2 : 0 < (x - (x₀ - δ)) / (x₀ + δ - x) := div_pos (by linarith [hx.1]) h1
  refine ⟨((x - (x₀ - δ)) / (x₀ + δ - x)) ^ 2, by positivity, ?_⟩
  unfold bre
  rw [Real.sqrt_sq h2.le]
  have h3 : (x - (x₀ - δ)) / (x₀ + δ - x) + 1 = 2 * δ / (x₀ + δ - x) := by field_simp; ring
  rw [h3]; field_simp; ring

/-- The behaviour at infinity. -/
theorem bmp_inf : Tendsto (bmp x₀ δ) (Bornology.cobounded ℂ) (𝓝 (x₀ + δ)) := by
  have h1 : Tendsto (fun z => ‖sq z + 1‖) (Bornology.cobounded ℂ) atTop := by
    have h2 : Tendsto (fun z : ℂ => Real.sqrt ‖z‖ - 1) (Bornology.cobounded ℂ) atTop :=
      tendsto_atTop_add_const_right _ _ (Real.tendsto_sqrt_atTop.comp tendsto_norm_cobounded_atTop)
    refine tendsto_atTop_mono (fun z => ?_) h2
    have := norm_sub_norm_le (sq z) (-1)
    rw [sub_neg_eq_add, norm_neg, norm_one, sq_norm] at this
    exact this
  have h3 : Tendsto (fun z => (2 * δ : ℂ) / (sq z + 1)) (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_div]
    exact tendsto_const_nhds.div_atTop h1
  have := (tendsto_const_nhds (x := (x₀ + δ : ℂ))).sub h3
  rwa [sub_zero] at this

end IGBlueprint.Lib.N50_2Fin.LastZ
