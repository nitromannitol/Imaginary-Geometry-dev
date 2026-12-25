import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # S07F, file A: the generator of the gap on polynomials of `cos (x/2)` and its eigenvectors -/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace MoT.S07F

/-- The generator of the stationary gap, read on polynomials in `z = cos (x/2)`:
`(k/8) ((1 - z²) p'' - (1 + 2w/k) z p')`. -/
def gen (k w : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := C (k / 8) * (1 - X ^ 2) * derivative (derivative p) - C ((k + 2 * w) / 8) * X * derivative p
  map_add' p q := by simp only [derivative_add]; ring
  map_smul' a p := by simp only [derivative_smul, RingHom.id_apply]; simp only [smul_eq_C_mul]; ring

theorem gen_apply (k w : ℝ) (p : ℝ[X]) : gen k w p =
    C (k / 8) * (1 - X ^ 2) * derivative (derivative p) - C ((k + 2 * w) / 8) * X * derivative p := rfl

/-- The eigenvalues (with the sign changed). -/
def lam (k w : ℝ) (n : ℕ) : ℝ := n * (k * n + 2 * w) / 8

theorem lam_strictMono {k w : ℝ} (hk : 0 < k) (hw : 0 < w) : StrictMono (lam k w) := by
  intro m n h
  have h1 : (m : ℝ) < n := Nat.cast_lt.2 h
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold lam
  have : (m : ℝ) * (k * m + 2 * w) < n * (k * n + 2 * w) := by
    have := mul_pos hk (sub_pos.2 h1)
    nlinarith [mul_pos hw (sub_pos.2 h1), mul_nonneg this.le h0, mul_nonneg this.le (h0.trans h1.le), mul_pos this (h0.trans_lt h1)]
  linarith

theorem gen_X_pow (k w : ℝ) (n : ℕ) :
    gen k w (X ^ (n + 2)) = (k * (n + 2) * (n + 1) / 8) • X ^ n - lam k w (n + 2) • X ^ (n + 2) := by
  apply Polynomial.funext
  intro r
  simp only [gen_apply, lam, derivative_X_pow, derivative_mul, derivative_C, eval_sub, eval_mul, eval_C, eval_X, eval_pow,
    eval_add, eval_one, eval_smul, smul_eq_mul, eval_zero, Nat.add_sub_cancel,
    show n + 2 - 1 = n + 1 from rfl]
  push_cast
  ring

/-- The eigenvectors. -/
def Eig (k w : ℝ) : Set ℝ[X] := {e | ∃ i : ℕ, gen k w e = -(lam k w i) • e}

/-- Each monomial is a sum of eigenvectors with different eigenvalues. -/
theorem monomial_eig {k w : ℝ} (hk : 0 < k) (hw : 0 < w) (n : ℕ) :
    ∃ e : ℕ → ℝ[X], (∀ i, gen k w (e i) = -(lam k w i) • e i) ∧ X ^ n = ∑ i ∈ Finset.range (n + 1), e i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      refine ⟨fun i => if i = 0 then 1 else 0, fun i => ?_, by simp⟩
      by_cases h : i = 0
      · subst h; simp [gen_apply, lam]
      · simp [h]
    | 1 =>
      refine ⟨fun i => if i = 1 then X else 0, fun i => ?_, by simp⟩
      by_cases h : i = 1
      · subst h
        apply Polynomial.funext
        intro r
        simp [gen_apply, lam]
      · simp [h]
    | n + 2 =>
      obtain ⟨e, he, hs⟩ := ih n (by omega)
      set c : ℝ := k * (n + 2) * (n + 1) / 8 with hc
      let b (i : ℕ) : ℝ := c / (lam k w (n + 2) - lam k w i)
      let S : ℝ[X] := ∑ i ∈ Finset.range (n + 1), b i • e i
      refine ⟨fun i => if i < n + 1 then b i • e i else if i = n + 2 then X ^ (n + 2) - S else 0, fun i => ?_, ?_⟩
      · by_cases h : i < n + 1
        · simp only [h, ite_true, map_smul, he i]
          rw [smul_comm]
        · by_cases h' : i = n + 2
          · subst h'
            simp only [h, ite_false, ite_true, map_sub, gen_X_pow, ← hc]
            have h1 : gen k w S = c • X ^ n - lam k w (n + 2) • S := by
              rw [hs, Finset.smul_sum, Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi' : lam k w i < lam k w (n + 2) := lam_strictMono hk hw (by have := Finset.mem_range.1 hi; omega)
              rw [map_smul, he i, smul_smul, smul_smul, ← sub_smul]
              congr 1
              have : lam k w (n + 2) - lam k w i ≠ 0 := (sub_pos.2 hi').ne'
              simp only [b]
              field_simp
              ring
            rw [h1, smul_sub, neg_smul, neg_smul]
            abel
          · simp [h, h']
      · rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [show ¬ (n + 1 < n + 1) from lt_irrefl _, show ¬ (n + 1 = n + 2) by omega,
          show ¬ (n + 2 < n + 1) by omega, ite_false, ite_true, add_zero]
        rw [Finset.sum_congr rfl (g := fun i => b i • e i) fun i hi => by simp [Finset.mem_range.1 hi]]
        change _ = S + (X ^ (n + 2) - S)
        abel

theorem mem_span_eig {k w : ℝ} (hk : 0 < k) (hw : 0 < w) (p : ℝ[X]) : p ∈ Submodule.span ℝ (Eig k w) := by
  rw [p.as_sum_range_C_mul_X_pow]
  refine Submodule.sum_mem _ fun n _ => ?_
  obtain ⟨e, he, hs⟩ := monomial_eig hk hw n
  rw [← smul_eq_C_mul, hs]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, he i⟩)

end MoT.S07F
