import IGBlueprint.Lib.N33_1FinIWin
import IGBlueprint.Lib.N33_1FinIAc

/-!
# Node 33.1: a force point in the radial clock

`Mark W V`: the point `V` moves by the flow of `W` on one side of `W` and meets `W` on a null set of times. Its angle
`an` seen from the moving interior point, read at the radial clock, solves the radial equation (`Mark.angle_eq`) and the
reciprocal gaps are integrable (`Mark.gap_int`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open scoped NNReal ENNReal Real Interval

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib

variable {W V : ℝ → ℝ} {u : ℂ} {τ : ℝ}

/-- A force point of the flow of `W`, to the right of `W` if `b = 0`, to the left if `b = 1`. -/
structure Mark (W V : ℝ → ℝ) (b : Prop) : Prop where
  int : ∀ T, 0 ≤ T → IntervalIntegrable (fun r => (V r - W r)⁻¹) volume 0 T
  eq : ∀ t, 0 ≤ t → V t = V 0 + ∫ r in (0 : ℝ)..t, 2 / (V r - W r)
  ne : ∀ᵐ r : ℝ, 0 ≤ r → V r ≠ W r
  right : ¬ b → ∀ t, 0 ≤ t → W t ≤ V t
  left : b → ∀ t, 0 ≤ t → V t ≤ W t

/-- The angle of a point `V` seen from `u`. -/
def an (W V : ℝ → ℝ) (u : ℂ) (t : ℝ) : ℝ := 2 * (fwdMap W t u - ((V t - W t : ℝ) : ℂ)).arg - dl W u t

/-! ### The angle of two points of the half-plane -/

theorem sin_arg_sub {z : ℂ} (hz : 0 < z.im) (y : ℝ) :
    Real.sin ((z - y).arg - z.arg) = y * z.im / (‖z - y‖ * ‖z‖) ∧
      Real.cos ((z - y).arg - z.arg) = (z.re ^ 2 + z.im ^ 2 - y * z.re) / (‖z - y‖ * ‖z‖) := by
  have h0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have h1 : z - y ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith
  have n0 := norm_pos_iff.2 h0
  have n1 := norm_pos_iff.2 h1
  rw [Real.sin_sub, Real.cos_sub, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg h0, Complex.cos_arg h1]
  constructor <;> field_simp <;> simp <;> ring

theorem cot_arg_sub {z : ℂ} (hz : 0 < z.im) {y : ℝ} (hy : y ≠ 0) :
    Real.cot ((z - y).arg - z.arg) = (z.re ^ 2 + z.im ^ 2 - y * z.re) / (y * z.im) := by
  have h1 : z - y ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith
  have h0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have n0 := norm_pos_iff.2 h0
  have n1 := norm_pos_iff.2 h1
  rw [Real.cot_eq_cos_div_sin, (sin_arg_sub hz y).1, (sin_arg_sub hz y).2]
  field_simp

theorem cot_add_pi' (x : ℝ) : Real.cot (x + π) = Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]

/-- The half gap lies in `(0, π)` and its distance to the ends is at least its sine. -/
theorem half_gap_mem {z : ℂ} (hz : 0 < z.im) {y : ℝ} {b : Prop} [Decidable b] (hr : ¬ b → 0 < y) (hl : b → y < 0) :
    let g := (z - y).arg - z.arg + if b then π else 0
    |y| * z.im / (‖z - y‖ * ‖z‖) ≤ g ∧ |y| * z.im / (‖z - y‖ * ‖z‖) ≤ π - g ∧
      0 < |y| * z.im / (‖z - y‖ * ‖z‖) := by
  intro g
  have h1 : 0 < (z - y).im := by simpa using hz
  have h1' : z - y ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have h0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have a1 := Complex.arg_nonneg_iff.2 hz.le
  have a2 := Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')
  have a3 := Complex.arg_nonneg_iff.2 h1.le
  have a4 := Complex.arg_lt_pi_iff.2 (Or.inr h1.ne')
  have n0 := norm_pos_iff.2 h0
  have n1 := norm_pos_iff.2 h1'
  have hs := (sin_arg_sub hz y).1
  have key : ∀ g : ℝ, 0 < Real.sin g → -π < g → g < π → Real.sin g ≤ g ∧ Real.sin g ≤ π - g := fun g h2 h3 h4 => by
    have h5 : 0 < g := by
      by_contra hn
      exact absurd h2 (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hn) h3.le))
    exact ⟨Real.sin_le h5.le, by rw [← Real.sin_pi_sub]; exact Real.sin_le (by linarith)⟩
  by_cases hb : b
  · have hy := hl hb
    have e : |y| * z.im / (‖z - y‖ * ‖z‖) = Real.sin g := by
      show _ = Real.sin (_ + if b then π else 0)
      rw [ite_eq_left hb, Real.sin_add_pi, hs, abs_of_neg hy]; ring
    have hp : 0 < |y| * z.im / (‖z - y‖ * ‖z‖) := by have := abs_pos.2 hy.ne; positivity
    have hg : g = (z - y).arg - z.arg + π := by show _ + (if b then π else 0) = _; rw [ite_eq_left hb]
    have hle : (z - y).arg - z.arg ≤ 0 := by
      by_contra hn
      have := Real.sin_nonneg_of_nonneg_of_le_pi (not_le.1 hn).le (by linarith)
      rw [hs] at this
      have : y * z.im / (‖z - y‖ * ‖z‖) < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hy hz) (by positivity)
      linarith
    have hlt : g < π := by
      rcases hle.eq_or_lt with h | h
      · rw [e, hg, h, zero_add, Real.sin_pi] at hp; exact absurd hp (lt_irrefl _)
      · rw [hg]; linarith
    have := key g (e ▸ hp) (by rw [hg]; linarith [Real.pi_pos]) hlt
    exact ⟨e ▸ this.1, e ▸ this.2, hp⟩
  · have hy := hr hb
    have hg : g = (z - y).arg - z.arg := by show _ + (if b then π else 0) = _; rw [ite_eq_right hb, add_zero]
    have e : |y| * z.im / (‖z - y‖ * ‖z‖) = Real.sin g := by rw [hg, hs, abs_of_pos hy]
    have hp : 0 < |y| * z.im / (‖z - y‖ * ‖z‖) := by have := abs_pos.2 hy.ne'; positivity
    have := key g (e ▸ hp) (by rw [hg]; linarith) (by rw [hg]; linarith)
    exact ⟨e ▸ this.1, e ▸ this.2, hp⟩

namespace Blow

variable (h : Blow W u τ)
include h

/-! ### The change of time -/

theorem image_ck {S : ℝ} (hS : 0 ≤ S) : ck W u '' Icc 0 (tm W u S) = Icc 0 S := by
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hm := (h.ck_strict (h.tm_nonneg hS) (h.tm_lt hS)).monotoneOn
    refine ⟨?_, ?_⟩
    · rw [← h.ck_zero]; exact hm ⟨le_rfl, h.tm_nonneg hS⟩ ht ht.1
    · rw [← h.ck_tm hS]; exact hm ht ⟨h.tm_nonneg hS, le_rfl⟩ ht.2
  · intro hs
    exact ⟨tm W u s, h.tm_mem hs, h.ck_tm hs.1⟩

/-- **The change of time in an integral.** -/
theorem change {S : ℝ} (hS : 0 ≤ S) {f : ℝ → ℝ}
    (hf : IntervalIntegrable (fun r => sp W u r * f r) volume 0 (tm W u S)) :
    IntervalIntegrable (fun s => f (tm W u s)) volume 0 S ∧
      ∫ s in (0 : ℝ)..S, f (tm W u s) = ∫ r in (0 : ℝ)..tm W u S, sp W u r * f r := by
  have hT := h.tm_nonneg hS
  have hu := h.alive hS
  have hd : ∀ t ∈ Icc 0 (tm W u S), HasDerivWithinAt (ck W u) (sp W u t) (Icc 0 (tm W u S)) t :=
    fun t ht => ck_deriv h.cont hT hu ht
  have hi := (h.ck_strict hT (h.tm_lt hS)).injOn
  have e : EqOn (fun r => |sp W u r| • f (tm W u (ck W u r))) (fun r => sp W u r * f r) (Icc 0 (tm W u S)) := by
    intro r hr
    show |sp W u r| • f (tm W u (ck W u r)) = _
    rw [h.tm_ck hr.1 (hr.2.trans_lt (h.tm_lt hS)), abs_of_pos (sp_pos h.cont hT hu hr), smul_eq_mul]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT] at hf
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hS, ← h.image_ck hS,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd hi]
    exact hf.congr_fun e.symm measurableSet_Icc
  · rw [intervalIntegral.integral_of_le hS, intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc, ← h.image_ck hS,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd hi]
    exact setIntegral_congr_fun measurableSet_Icc e

end Blow

end IGBlueprint.Lib.N33_1Fin
