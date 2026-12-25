import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import LQGMetric.Statement.Field

/-!
# Cutting a test function into dyadic cells

A smooth partition of unity on the plane by the cells of side `2⁻ⁿ`, and the test function `φ`
cut down to a finite family of cells.
-/

set_option autoImplicit false

open Set Topology Real
open scoped ContDiff Distributions
open LQGMetric

namespace IGBlueprint.PrintedIV.R4A

/-- A smooth bump on the line with translates adding up to one. -/
noncomputable def lineBump (s : ℝ) : ℝ := smoothTransition (s + 1) - smoothTransition s

theorem lineBump_nonneg (s : ℝ) : 0 ≤ lineBump s :=
  sub_nonneg.2 (smoothTransition.monotone (by linarith))

theorem lineBump_le_one (s : ℝ) : lineBump s ≤ 1 := by
  have h1 := smoothTransition.le_one (s + 1)
  have h2 := smoothTransition.nonneg s
  unfold lineBump
  linarith

theorem abs_le_one_of_lineBump_ne {s : ℝ} (h : lineBump s ≠ 0) : |s| ≤ 1 := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · by_contra h1
    push Not at h1
    exact h (by
      unfold lineBump
      rw [smoothTransition.zero_of_nonpos (by linarith),
        smoothTransition.zero_of_nonpos (by linarith), sub_zero])
  · by_contra h1
    push Not at h1
    exact h (by
      unfold lineBump
      rw [smoothTransition.one_of_one_le (by linarith),
        smoothTransition.one_of_one_le h1.le, sub_self])

theorem sum_lineBump {s : ℝ} {a b : ℤ} (ha : (a : ℝ) ≤ s) (hb : s ≤ b) :
    ∑ k ∈ Finset.Icc a b, lineBump (s - k) = 1 := by
  have key : ∀ m : ℕ, ∑ k ∈ Finset.Icc a (a + m), lineBump (s - k)
      = smoothTransition (s - a + 1) - smoothTransition (s - ((a + m : ℤ) : ℝ)) := by
    intro m
    induction m with
    | zero => simp [lineBump]
    | succ m ih =>
      have e : Finset.Icc a (a + ((m + 1 : ℕ) : ℤ))
          = insert (a + (m : ℤ) + 1) (Finset.Icc a (a + (m : ℤ))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast
        omega
      rw [e, Finset.sum_insert (by simp), ih]
      have e2 : s - ((a + (m : ℤ) + 1 : ℤ) : ℝ) + 1 = s - ((a + (m : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      have e3 : s - ((a + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) = s - ((a + (m : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; ring
      unfold lineBump
      rw [e2, e3]
      ring
  have hab : a ≤ b := by exact_mod_cast ha.trans hb
  obtain ⟨m, hm⟩ := Int.le.dest hab
  rw [← hm, key m, hm, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- The cell function of index `k` at scale `2⁻ⁿ`. -/
noncomputable def cellFn (n : ℕ) (k : ℤ × ℤ) (y : ℂ) : ℝ :=
  lineBump (2 ^ n * y.re - k.1) * lineBump (2 ^ n * y.im - k.2)

/-- The square which carries `cellFn n k`. -/
def cellBox (n : ℕ) (k : ℤ × ℤ) : Set ℂ :=
  {y | |2 ^ n * y.re - k.1| ≤ 1 ∧ |2 ^ n * y.im - k.2| ≤ 1}

theorem mem_cellBox_of_ne {n : ℕ} {k : ℤ × ℤ} {y : ℂ} (h : cellFn n k y ≠ 0) :
    y ∈ cellBox n k :=
  ⟨abs_le_one_of_lineBump_ne (left_ne_zero_of_mul h),
    abs_le_one_of_lineBump_ne (right_ne_zero_of_mul h)⟩

theorem cellFn_nonneg (n : ℕ) (k : ℤ × ℤ) (y : ℂ) : 0 ≤ cellFn n k y :=
  mul_nonneg (lineBump_nonneg _) (lineBump_nonneg _)

theorem cellFn_le_one (n : ℕ) (k : ℤ × ℤ) (y : ℂ) : cellFn n k y ≤ 1 :=
  mul_le_one₀ (lineBump_le_one _) (lineBump_nonneg _) (lineBump_le_one _)

theorem isClosed_cellBox (n : ℕ) (k : ℤ × ℤ) : IsClosed (cellBox n k) := by
  have h1 : Continuous fun y : ℂ => |2 ^ n * y.re - k.1| :=
    ((continuous_const.mul Complex.continuous_re).sub continuous_const).abs
  have h2 : Continuous fun y : ℂ => |2 ^ n * y.im - k.2| :=
    ((continuous_const.mul Complex.continuous_im).sub continuous_const).abs
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)

theorem dist_le_of_mem_cellBox {n : ℕ} {k : ℤ × ℤ} {x y : ℂ} (hx : x ∈ cellBox n k)
    (hy : y ∈ cellBox n k) : dist x y ≤ 4 * (2 ^ n)⁻¹ := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have key : ∀ a b c : ℝ, |2 ^ n * a - c| ≤ 1 → |2 ^ n * b - c| ≤ 1 →
      |a - b| ≤ 2 * (2 ^ n)⁻¹ := by
    intro a b c h1 h3
    have h4 : |2 ^ n * a - 2 ^ n * b| ≤ 2 := by
      have := abs_sub_le (2 ^ n * a) c (2 ^ n * b)
      rw [abs_sub_comm c] at this
      linarith
    rw [← mul_sub, abs_mul, abs_of_pos h2] at h4
    rw [← div_eq_mul_inv, le_div_iff₀ h2, mul_comm]
    exact h4
  have h1 := key x.re y.re k.1 hx.1 hy.1
  have h3 := key x.im y.im k.2 hx.2 hy.2
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  linarith

theorem contDiff_cellFn (n : ℕ) (k : ℤ × ℤ) : ContDiff ℝ ∞ (cellFn n k) := by
  have h : ContDiff ℝ ∞ lineBump :=
    (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub smoothTransition.contDiff
  exact (h.comp ((contDiff_const.mul Complex.reCLM.contDiff).sub contDiff_const)).mul
    (h.comp ((contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const))

/-- The indices of the cells of side `2⁻ⁿ` in the square of half side `N`. -/
def cellIndex (n N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N * 2 ^ n : ℤ)) (N * 2 ^ n) ×ˢ Finset.Icc (-(N * 2 ^ n : ℤ)) (N * 2 ^ n)

theorem sum_cellFn {n N : ℕ} {y : ℂ} (hy : ‖y‖ ≤ N) : ∑ k ∈ cellIndex n N, cellFn n k y = 1 := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have key : ∀ a : ℝ, |a| ≤ N →
      ∑ k ∈ Finset.Icc (-(N * 2 ^ n : ℤ)) (N * 2 ^ n), lineBump (2 ^ n * a - k) = 1 := by
    intro a ha
    rw [abs_le] at ha
    refine sum_lineBump ?_ ?_
    · push_cast
      nlinarith [mul_le_mul_of_nonneg_left ha.1 h2.le]
    · push_cast
      nlinarith [mul_le_mul_of_nonneg_left ha.2 h2.le]
  unfold cellIndex cellFn
  rw [Finset.sum_product]
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul, key _ ((Complex.abs_re_le_norm y).trans hy),
    key _ ((Complex.abs_im_le_norm y).trans hy), one_mul]

/-- The test function `φ` cut down to the cells in `S`. -/
noncomputable def cutOn {U : TopologicalSpace.Opens ℂ} (φ : TestOn U) (n : ℕ)
    (S : Finset (ℤ × ℤ)) : TestOn U :=
  ⟨fun y => φ y * ∑ k ∈ S, cellFn n k y,
    φ.contDiff.mul (ContDiff.sum fun k _ => contDiff_cellFn n k),
    φ.hasCompactSupport.mul_right,
    (tsupport_mul_subset_left).trans φ.tsupport_subset⟩

@[simp] theorem cutOn_apply {U : TopologicalSpace.Opens ℂ} (φ : TestOn U) (n : ℕ)
    (S : Finset (ℤ × ℤ)) (y : ℂ) : cutOn φ n S y = φ y * ∑ k ∈ S, cellFn n k y := rfl

/-- A distribution on a cut function is the sum over the cells. -/
theorem apply_cutOn {U : TopologicalSpace.Opens ℂ} (T : DistOn U) (φ : TestOn U) (n : ℕ)
    (S : Finset (ℤ × ℤ)) : T (cutOn φ n S) = ∑ k ∈ S, T (cutOn φ n {k}) := by
  induction S using Finset.induction with
  | empty =>
    have e : cutOn φ n ∅ = 0 := by
      ext y
      simp
    rw [e, map_zero, Finset.sum_empty]
  | insert a S ha ih =>
    have e : cutOn φ n (insert a S) = cutOn φ n {a} + cutOn φ n S := by
      ext y
      simp [Finset.sum_insert ha, mul_add]
    rw [e, map_add, ih, Finset.sum_insert ha]

end IGBlueprint.PrintedIV.R4A
