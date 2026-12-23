import IGBlueprint.Lib.N77_2FinCuts

/-!
# Node 50.2, step `LastStep`: the logarithm about a second centre

`lam a ζ = ζ + log (1 + a e^{-ζ})`: if `ζ` is a logarithm of `x - p`, then `lam (p - p') ζ` is a logarithm of `x - p'`, for all `x` which are far
from `p` compared with `p - p'`. The map commutes with full turns, is close to the identity and has the inverse `lam (-a)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint

/-- The correction. -/
def cor (a ζ : ℂ) : ℂ := Complex.log (1 + a * Complex.exp (-ζ))

/-- The logarithm about the second centre. -/
def lam (a ζ : ℂ) : ℂ := ζ + cor a ζ

/-- The far points. -/
def Far (a : ℂ) : Set ℂ := {ζ | 4 * ‖a‖ < Real.exp ζ.re}

variable {a ζ w : ℂ}

theorem isOpen_far (a : ℂ) : IsOpen (Far a) :=
  isOpen_lt continuous_const (Real.continuous_exp.comp Complex.continuous_re)

theorem convex_far (a : ℂ) : Convex ℝ (Far a) := by
  by_cases h : a = 0
  · have : Far a = univ := by ext ζ; simp [Far, h, Real.exp_pos]
    rw [this]; exact convex_univ
  · have : Far a = {ζ : ℂ | Real.log (4 * ‖a‖) < ζ.re} := by
      ext ζ; exact (Real.log_lt_iff_lt_exp (by have := norm_pos_iff.2 h; positivity)).symm
    rw [this]; exact convex_halfSpace_re_gt _

theorem far_mono {ζ' : ℂ} (h : ζ ∈ Far a) (h' : ζ.re ≤ ζ'.re) : ζ' ∈ Far a :=
  lt_of_lt_of_le h (Real.exp_le_exp.2 h')

theorem far_neg : ζ ∈ Far (-a) ↔ ζ ∈ Far a := by unfold Far; simp

theorem small (h : ζ ∈ Far a) : ‖a * Complex.exp (-ζ)‖ < 1 / 4 := by
  have h : 4 * ‖a‖ < Real.exp ζ.re := h
  have h1 : ‖a * Complex.exp (-ζ)‖ = ‖a‖ / Real.exp ζ.re := by
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Real.exp_neg, div_eq_mul_inv]
  rw [h1, div_lt_iff₀ (Real.exp_pos _)]; linarith

theorem slit (h : ζ ∈ Far a) : 1 + a * Complex.exp (-ζ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_of_norm_lt_one ((small h).trans (by norm_num))

theorem exp_lam (h : ζ ∈ Far a) : Complex.exp (lam a ζ) = Complex.exp ζ + a := by
  unfold lam cor
  rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (slit h)), mul_add, mul_one, mul_left_comm, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero, mul_one]

theorem far_deck (n : ℤ) : deck n ζ ∈ Far a ↔ ζ ∈ Far a := by
  unfold Far deck; simp [fullTurn]

theorem lam_deck (a : ℂ) (n : ℤ) (ζ : ℂ) : lam a (deck n ζ) = deck n (lam a ζ) := by
  have h1 : Complex.exp (-(deck n ζ)) = Complex.exp (-ζ) := by
    have : -(deck n ζ) = -ζ + ((-n : ℤ) : ℂ) * (2 * π * Complex.I) := by unfold deck fullTurn; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold lam cor
  rw [h1]; unfold deck; ring

theorem hasDerivAt_cor (h : ζ ∈ Far a) :
    HasDerivAt (cor a) (-(a * Complex.exp (-ζ)) / (1 + a * Complex.exp (-ζ))) ζ := by
  have h1 : HasDerivAt (fun z : ℂ => 1 + a * Complex.exp (-z)) (-(a * Complex.exp (-ζ))) ζ := by
    have := (((hasDerivAt_neg ζ).cexp).const_mul a).const_add 1
    exact this.congr_deriv (by ring)
  exact h1.clog (slit h)

theorem norm_deriv_cor (h : ζ ∈ Far a) : ‖-(a * Complex.exp (-ζ)) / (1 + a * Complex.exp (-ζ))‖ ≤ 1 / 3 := by
  have h1 := small h
  have h2 : 3 / 4 ≤ ‖1 + a * Complex.exp (-ζ)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(a * Complex.exp (-ζ)))
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  rw [norm_div, norm_neg, div_le_iff₀ (by linarith)]
  linarith

/-- The correction is a contraction. -/
theorem cor_lip (h : ζ ∈ Far a) (h' : w ∈ Far a) : ‖cor a w - cor a ζ‖ ≤ 1 / 3 * ‖w - ζ‖ :=
  (convex_far a).norm_image_sub_le_of_norm_hasDerivWithin_le (fun _ hz => (hasDerivAt_cor hz).hasDerivWithinAt)
    (fun _ hz => norm_deriv_cor hz) h h'

theorem hasDerivAt_lam (h : ζ ∈ Far a) : HasDerivAt (lam a) (1 + a * Complex.exp (-ζ))⁻¹ ζ := by
  have h1 := (hasDerivAt_id ζ).add (hasDerivAt_cor h)
  have h0 := Complex.slitPlane_ne_zero (slit h)
  refine h1.congr_deriv ?_
  generalize a * Complex.exp (-ζ) = x at h0
  rw [← sub_eq_zero]
  have : 1 + -x / (1 + x) - (1 + x)⁻¹ = (1 + x - x - 1) / (1 + x) := by field_simp; ring
  rw [this]; simp

theorem lam_cont (a : ℂ) : ContinuousOn (lam a) (Far a) := fun _ h => (hasDerivAt_lam h).continuousAt.continuousWithinAt

/-- The secants of the map have a small argument. -/
theorem lam_quot (h : ζ ∈ Far a) (h' : w ∈ Far a) (hne : w ≠ ζ) : ‖(lam a w - lam a ζ) / (w - ζ) - 1‖ ≤ 1 / 3 := by
  have h0 := sub_ne_zero.2 hne
  have h1 : (lam a w - lam a ζ) / (w - ζ) - 1 = (cor a w - cor a ζ) / (w - ζ) := by
    unfold lam; field_simp; ring
  rw [h1, norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]
  exact cor_lip h h'

theorem lam_inj (a : ℂ) : InjOn (lam a) (Far a) := by
  intro x hx y hy e
  by_contra hne
  have := lam_quot hy hx hne
  rw [e, sub_self, zero_div, zero_sub, norm_neg, norm_one] at this
  norm_num at this

theorem norm_cor (h : ζ ∈ Far a) : ‖cor a ζ‖ ≤ 1 / 2 := by
  have h1 := small h
  have := Complex.norm_log_one_add_half_le_self (z := a * Complex.exp (-ζ)) (by linarith)
  unfold cor
  linarith

/-- Twice as far. -/
def Far' (a : ℂ) : Set ℂ := {ζ | 16 * ‖a‖ < Real.exp ζ.re}

theorem far'_sub : Far' a ⊆ Far a := fun ζ h => by
  have h : 16 * ‖a‖ < Real.exp ζ.re := h
  show 4 * ‖a‖ < _; linarith [norm_nonneg a]

theorem lam_far (h : ζ ∈ Far' a) : lam a ζ ∈ Far (-a) := by
  have h : 16 * ‖a‖ < Real.exp ζ.re := h
  show 4 * ‖-a‖ < Real.exp (lam a ζ).re
  rw [norm_neg, ← Complex.norm_exp, exp_lam (far'_sub h)]
  have h1 := norm_sub_norm_le (Complex.exp ζ) (-a)
  rw [sub_neg_eq_add, norm_neg, Complex.norm_exp] at h1
  linarith [norm_nonneg a]

theorem lam_lam (h : ζ ∈ Far' a) : lam (-a) (lam a ζ) = ζ := by
  have h1 := lam_far h
  have h2 := exp_lam h1
  rw [exp_lam (far'_sub h), add_neg_cancel_right] at h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have h3 : ‖lam (-a) (lam a ζ) - ζ‖ ≤ 1 := by
    have e : lam (-a) (lam a ζ) - ζ = cor (-a) (lam a ζ) + cor a ζ := by
      show lam a ζ + cor (-a) (lam a ζ) - ζ = _
      show ζ + cor a ζ + cor (-a) (lam a ζ) - ζ = _
      ring
    rw [e]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (norm_cor h1) (norm_cor (far'_sub h))
      _ = 1 := by norm_num
  have h4 : (n : ℝ) = 0 := by
    rw [hn, add_sub_cancel_left, norm_mul, Complex.norm_intCast] at h3
    have h5 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [h5] at h3
    have h6 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_gt_three, abs_nonneg (n : ℝ)]
    have h7 : |n| < 1 := by exact_mod_cast h6
    exact_mod_cast Int.abs_lt_one_iff.1 h7
  have h5 : n = 0 := by exact_mod_cast h4
  rw [hn, h5]; simp

end IGBlueprint.Lib.N50_2Fin.LastZ
