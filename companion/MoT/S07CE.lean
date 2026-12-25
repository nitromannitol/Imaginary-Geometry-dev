import Mathlib

/-!
# 7.3, part E: the step of `exp(i N + A/2)` (algebra)

If `n = c₁ q + ½ c₂ (q² - Δ) + O(R)` and `v = c₁² Δ + O(R)`, then
`exp(i n + v/2) = 1 + i c₁ q + ½ (i c₂ - c₁²)(q² - Δ) + O(R)`.
-/

set_option autoImplicit false
noncomputable section

open Complex Set

namespace MoT.S07C

theorem seg_bound {F F' : ℝ → ℂ} {K : ℝ} (h : ∀ θ : ℝ, HasDerivAt F (F' θ) θ) (hb : ∀ θ ∈ Icc (0 : ℝ) 1, ‖F' θ‖ ≤ K) :
    ‖F 1 - F 0‖ ≤ K :=
  norm_image_sub_le_of_norm_deriv_le_segment_01' (fun θ _ => (h θ).hasDerivWithinAt) fun θ hθ => hb θ (Ico_subset_Icc_self hθ)

theorem deriv_exp_mul (x : ℂ) (θ : ℝ) : HasDerivAt (fun θ : ℝ => exp (θ * x)) (x * exp (θ * x)) θ := by
  have h0 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 θ := ofRealCLM.hasDerivAt
  have := (h0.mul_const x).cexp
  simpa [mul_comm] using this

theorem re_smul_le {x : ℂ} {B : ℝ} (hB : 0 ≤ B) (hx : x.re ≤ B) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : ((θ : ℂ) * x).re ≤ B := by
  rw [re_ofReal_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx hθ.1, mul_le_mul_of_nonneg_right hθ.2 hB]

theorem norm_smul_le {x : ℂ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : ‖(θ : ℂ) * x‖ ≤ ‖x‖ := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hθ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hθ.2

theorem exp1 {x : ℂ} {B : ℝ} (hB : 0 ≤ B) (hx : x.re ≤ B) : ‖exp x - 1‖ ≤ ‖x‖ * Real.exp B := by
  have h := seg_bound (F := fun θ : ℝ => exp (θ * x)) (K := ‖x‖ * Real.exp B) (deriv_exp_mul x) fun θ hθ => by
    rw [norm_mul, norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (re_smul_le hB hx hθ)) (norm_nonneg _)
  simpa using h

theorem exp2 {x : ℂ} {B : ℝ} (hB : 0 ≤ B) (hx : x.re ≤ B) : ‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp B := by
  have h0 : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 θ := fun θ => ofRealCLM.hasDerivAt
  have h := seg_bound (F := fun θ : ℝ => exp (θ * x) - θ * x) (F' := fun θ => x * exp (θ * x) - 1 * x)
    (K := ‖x‖ ^ 2 * Real.exp B) (fun θ => (deriv_exp_mul x θ).sub ((h0 θ).mul_const x)) fun θ hθ => by
    rw [show x * exp (θ * x) - 1 * x = x * (exp (θ * x) - 1) by ring, norm_mul]
    have h1 := (exp1 hB (re_smul_le hB hx hθ)).trans
      (mul_le_mul_of_nonneg_right (norm_smul_le (x := x) hθ) (Real.exp_pos B).le)
    calc _ ≤ ‖x‖ * (‖x‖ * Real.exp B) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by ring
  refine le_of_eq_of_le (congrArg _ ?_) h
  simp; ring

theorem exp3 {x : ℂ} {B : ℝ} (hB : 0 ≤ B) (hx : x.re ≤ B) : ‖exp x - 1 - x - x ^ 2 / 2‖ ≤ ‖x‖ ^ 3 * Real.exp B := by
  have h0 : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 θ := fun θ => ofRealCLM.hasDerivAt
  have h := seg_bound (F := fun θ : ℝ => exp (θ * x) - θ * x - (θ : ℂ) ^ 2 * (x ^ 2 / 2))
    (F' := fun θ => x * (exp (θ * x) - 1 - θ * x)) (K := ‖x‖ ^ 3 * Real.exp B) (fun θ => by
      refine (((deriv_exp_mul x θ).sub ((h0 θ).mul_const x)).sub (((h0 θ).pow 2).mul_const (x ^ 2 / 2))).congr_deriv ?_
      push_cast; ring) fun θ hθ => by
    have h1 := (exp2 hB (re_smul_le hB hx hθ)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le (x := x) hθ) 2) (Real.exp_pos B).le)
    rw [norm_mul]
    calc _ ≤ ‖x‖ * (‖x‖ ^ 2 * Real.exp B) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by ring
  refine le_of_eq_of_le (congrArg _ ?_) h
  simp; ring

/-- The numbers of one cell: `q` the increment, `w` the weight, `R` the error. -/
structure Num (q Δ w M R : ℝ) : Prop where
  Δ0 : 0 ≤ Δ
  Δw : Δ ≤ w
  wM : w ≤ M
  R0 : 0 ≤ R
  Rle : R ≤ w + |q| ^ 3
  q3 : |q| ^ 3 ≤ R
  w2 : w ^ 2 ≤ (1 + M) * R
  wq : w * |q| ≤ (1 + M) * R
  w3 : w ^ 3 ≤ M * (1 + M) * R

variable {q Δ w M R : ℝ}

/-- The product of the first order error and the first order term. -/
theorem prod_le (H : Num q Δ w M R) {C X Y : ℝ} (hC : 0 ≤ C) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hY : Y ≤ 3 * C * (|q| + w)) (hX : X ≤ 3 * C * (|q| + w))
    (hX' : X ≤ C * R + C / 2 * (q ^ 2 + Δ) + C * w) : X * Y ≤ 18 * C ^ 2 * (1 + 3 * (1 + M)) * R := by
  have hw : 0 ≤ w := H.Δ0.trans H.Δw
  have hq := abs_nonneg q
  have hM : 0 ≤ M := hw.trans H.wM
  have h1 := H.q3; have h2 := H.w2; have h3 := H.wq
  have hR := H.R0
  have hMR := mul_nonneg hM hR
  suffices X * Y ≤ 9 * C ^ 2 * (2 * (|q| ^ 3 + w ^ 2 + w * |q| + w * |q|)) by
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_left (by nlinarith : 2 * (|q| ^ 3 + w ^ 2 + w * |q| + w * |q|) ≤
      2 * ((1 + 3 * (1 + M)) * R)) (by positivity : 0 ≤ 9 * C ^ 2)
    linarith
  rcases le_total (|q|) 1 with h | h
  · have hX2 : X ≤ 3 * C * (w + q ^ 2) := by
      have a1 : |q| ^ 3 ≤ q ^ 2 := by rw [← sq_abs]; nlinarith [sq_nonneg |q|]
      have a2 := mul_le_mul_of_nonneg_left (H.Rle.trans (add_le_add le_rfl a1)) hC
      have a3 := mul_le_mul_of_nonneg_left H.Δw (by positivity : 0 ≤ C / 2)
      nlinarith [mul_nonneg hC hw, mul_nonneg hC (sq_nonneg q)]
    have a4 := mul_le_mul hX2 hY hY0 (by positivity)
    have a5 : (w + q ^ 2) * (|q| + w) ≤ |q| ^ 3 + w ^ 2 + w * |q| + w * |q| := by
      rw [← sq_abs]
      nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hw hq)]
    have a6 := mul_le_mul_of_nonneg_left a5 (by positivity : 0 ≤ 9 * C ^ 2)
    have a7 : 0 ≤ |q| ^ 3 + w ^ 2 + w * |q| + w * |q| := by positivity
    nlinarith [mul_nonneg (sq_nonneg C) a7]
  · have a4 := mul_le_mul hX hY hY0 (by positivity)
    have a5 : (|q| + w) * (|q| + w) ≤ |q| ^ 3 + w ^ 2 + w * |q| + w * |q| := by
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg |q|)]
    have a6 := mul_le_mul_of_nonneg_left a5 (by positivity : 0 ≤ 9 * C ^ 2)
    have a7 : 0 ≤ |q| ^ 3 + w ^ 2 + w * |q| + w * |q| := by positivity
    nlinarith [mul_nonneg (sq_nonneg C) a7]

/-- The constant of the exponential step. -/
def CE (C M : ℝ) : ℝ :=
  8 * C ^ 3 * (4 * (1 + M * (1 + M))) * Real.exp (C * M) + 2 * C + 18 * C ^ 2 * (1 + 3 * (1 + M))

/-- **The exponential step.** -/
theorem exp_step (H : Num q Δ w M R) {C c1 c2 n v : ℝ} (hC : 0 ≤ C)
    (hn : |n - c1 * q - c2 / 2 * (q ^ 2 - Δ)| ≤ C * R) (hv : |v - c1 ^ 2 * Δ| ≤ C * R)
    (hn' : |n| ≤ C * (|q| + w)) (hv' : |v| ≤ C * w) (h1 : |c1| ≤ C) (h2 : |c2| ≤ C) :
    ‖exp (I * n + v / 2) - 1 - (I * c1 * q + (I * c2 - c1 ^ 2) / 2 * (q ^ 2 - Δ))‖ ≤ CE C M * R := by
  have hw : 0 ≤ w := H.Δ0.trans H.Δw
  have hq := abs_nonneg q
  have hM : 0 ≤ M := hw.trans H.wM
  have hR := H.R0
  have hnv : ∀ a b : ℝ, ‖I * a + b / 2‖ ≤ |a| + |b| := fun a b => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, norm_real, norm_div, norm_real, Complex.norm_two, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [abs_nonneg b]
  have hx : ‖I * n + v / 2‖ ≤ 2 * C * (|q| + w) := by
    refine (hnv n v).trans ?_
    nlinarith [mul_nonneg hC hq]
  have hre : (I * n + v / 2 : ℂ).re ≤ C * M := by
    have : (I * n + v / 2 : ℂ).re = v / 2 := by simp
    rw [this]
    have := (le_abs_self v).trans (hv'.trans (mul_le_mul_of_nonneg_left H.wM hC))
    linarith [mul_nonneg hC hM]
  have e3 := exp3 (mul_nonneg hC hM) hre
  have e3' : ‖(I * n + v / 2 : ℂ)‖ ^ 3 ≤ 8 * C ^ 3 * (4 * (1 + M * (1 + M))) * R := by
    have a1 := pow_le_pow_left₀ (norm_nonneg _) hx 3
    have a2 : (|q| + w) ^ 3 ≤ 4 * (|q| ^ 3 + w ^ 3) := by
      nlinarith [mul_nonneg (add_nonneg hq hw) (sq_nonneg (|q| - w))]
    have a3 : (|q| + w) ^ 3 ≤ 4 * (1 + M * (1 + M)) * R := by linarith [H.q3, H.w3]
    have a4 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 8 * C ^ 3)
    calc _ ≤ _ := a1
      _ = 8 * C ^ 3 * (|q| + w) ^ 3 := by ring
      _ ≤ _ := a4.trans (le_of_eq (by ring))
  have e4 := mul_le_mul_of_nonneg_right e3' (Real.exp_pos (C * M)).le
  have hc1q : ‖(I * c1 * q : ℂ)‖ ≤ C * |q| := by
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h1 hq
  have hY : ‖(I * n + v / 2 + I * c1 * q : ℂ)‖ ≤ 3 * C * (|q| + w) := by
    refine (norm_add_le _ _).trans ?_
    nlinarith [mul_nonneg hC hw]
  have hX : ‖(I * n + v / 2 - I * c1 * q : ℂ)‖ ≤ 3 * C * (|q| + w) := by
    refine (norm_sub_le _ _).trans ?_
    nlinarith [mul_nonneg hC hw]
  have hX' : ‖(I * n + v / 2 - I * c1 * q : ℂ)‖ ≤ C * R + C / 2 * (q ^ 2 + Δ) + C * w := by
    have e : (I * n + v / 2 - I * c1 * q : ℂ) = I * ((n - c1 * q : ℝ) : ℂ) + v / 2 := by push_cast; ring
    rw [e]
    refine (hnv _ _).trans ?_
    have a1 : |n - c1 * q| ≤ C * R + |c2 / 2 * (q ^ 2 - Δ)| := by
      have := abs_add_le (n - c1 * q - c2 / 2 * (q ^ 2 - Δ)) (c2 / 2 * (q ^ 2 - Δ))
      rw [sub_add_cancel] at this
      linarith
    have a2 : |c2 / 2 * (q ^ 2 - Δ)| ≤ C / 2 * (q ^ 2 + Δ) := by
      rw [abs_mul, abs_div, abs_two]
      refine mul_le_mul (by linarith) ?_ (abs_nonneg _) (by positivity)
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg q, H.Δ0]
    linarith
  have hp := prod_le H hC (norm_nonneg _) (norm_nonneg _) hY hX hX'
  have key : exp (I * n + v / 2) - 1 - (I * c1 * q + (I * c2 - c1 ^ 2) / 2 * (q ^ 2 - Δ)) =
      (exp (I * n + v / 2) - 1 - (I * n + v / 2) - (I * n + v / 2) ^ 2 / 2) +
      (I * ((n - c1 * q - c2 / 2 * (q ^ 2 - Δ) : ℝ) : ℂ) + ((v - c1 ^ 2 * Δ : ℝ) : ℂ) / 2) +
      (I * n + v / 2 - I * c1 * q) * (I * n + v / 2 + I * c1 * q) / 2 := by
    push_cast
    linear_combination ((c1 : ℂ) ^ 2 * q ^ 2 / 2) * I_sq
  rw [key]
  have t1 : ‖(I * n + v / 2 - I * c1 * q) * (I * n + v / 2 + I * c1 * q) / 2‖ ≤ 18 * C ^ 2 * (1 + 3 * (1 + M)) * R := by
    rw [norm_div, norm_mul, Complex.norm_two]
    have : 0 ≤ 18 * C ^ 2 * (1 + 3 * (1 + M)) * R := by positivity
    linarith
  refine (norm_add₃_le).trans ?_
  have t2 := (hnv (n - c1 * q - c2 / 2 * (q ^ 2 - Δ)) (v - c1 ^ 2 * Δ)).trans (add_le_add hn hv)
  rw [CE]
  linarith [e3.trans e4]

end MoT.S07C
