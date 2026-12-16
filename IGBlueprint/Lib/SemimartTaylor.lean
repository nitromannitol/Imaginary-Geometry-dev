import IGBlueprint.Lib.SemimartStep
import QuantumZipper.Proofs.ItoLite.Dynkin

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # The Itô generator on `ι → ℝ` and the pathwise one-step bound

For `F : (ι → ℝ) → ℝ`, `∂ᵢF(x) = DF(x) eᵢ` and `Hᵢⱼ(x) = D²F(x) eᵢ eⱼ`. The generator at `x` with
drift `β` and bracket density `α` is `DF(x) β + ½ ∑ᵢⱼ αᵢⱼ Hᵢⱼ(x)` (`itoGen`).

One step from `x` with martingale increment `m`, drift increment `d` and bracket increment `A`:
the *main* term `∑ᵢ dᵢ ∂ᵢF + ½ ∑ᵢⱼ Aᵢⱼ Hᵢⱼ` and the *martingale* term
`∑ᵢ mᵢ ∂ᵢF + ½ ∑ᵢⱼ Hᵢⱼ (mᵢ mⱼ − Aᵢⱼ)` leave an error
`|F(x + m + d) − F(x) − main − mart| ≤ C‖m + d‖³ + ½ C (2‖m‖‖d‖ + ‖d‖²)` (`abs_step_err_le`). -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First partials. -/
def D1 (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (i : ι) : ℝ := fderiv ℝ F x (e i)

/-- Second partials. -/
def D2 (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (i j : ι) : ℝ := fderiv ℝ (fderiv ℝ F) x (e i) (e j)

/-- **The Itô generator.** -/
def itoGen (F : (ι → ℝ) → ℝ) (x β : ι → ℝ) (α : ι → ι → ℝ) : ℝ :=
  fderiv ℝ F x β + (1 / 2) * ∑ i, ∑ j, α i j * D2 F x i j

/-- The main (drift and bracket) term of one step. -/
def mainTerm (F : (ι → ℝ) → ℝ) (x d : ι → ℝ) (A : ι → ι → ℝ) : ℝ :=
  ∑ i, d i * D1 F x i + (1 / 2) * ∑ i, ∑ j, A i j * D2 F x i j

/-- The martingale term of one step. -/
def martTerm (F : (ι → ℝ) → ℝ) (x m : ι → ℝ) (A : ι → ι → ℝ) : ℝ :=
  ∑ i, m i * D1 F x i + (1 / 2) * ∑ i, ∑ j, D2 F x i j * (m i * m j - A i j)

theorem itoGen_eq (F : (ι → ℝ) → ℝ) (x β : ι → ℝ) (α : ι → ι → ℝ) :
    itoGen F x β α = ∑ i, β i * D1 F x i + (1 / 2) * ∑ i, ∑ j, α i j * D2 F x i j := by
  rw [itoGen, clm_apply_eq_sum]; rfl

theorem abs_D1_le {F : (ι → ℝ) → ℝ} {C : ℝ} (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (x : ι → ℝ)
    (i : ι) : |D1 F x i| ≤ C :=
  (abs_clm_e_le _ i).trans (hD1 x)

theorem abs_D2_le {F : (ι → ℝ) → ℝ} {C : ℝ} (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (x : ι → ℝ) (i j : ι) : |D2 F x i j| ≤ C :=
  (abs_bilin_e_le _ i j).trans (hD2 x)

theorem continuous_D1 {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (i : ι) :
    Continuous fun x => D1 F x i :=
  (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem continuous_D2 {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (i j : ι) :
    Continuous fun x => D2 F x i j :=
  (((hF.fderiv_right (show 2 + 1 ≤ (3 : WithTop ℕ∞) by norm_num)).continuous_fderiv
    (by norm_num)).clm_apply continuous_const).clm_apply continuous_const

/-- **The pathwise one-step bound.** -/
theorem abs_step_err_le {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    (x m d : ι → ℝ) (A : ι → ι → ℝ) :
    |F (x + (m + d)) - F x - mainTerm F x d A - martTerm F x m A| ≤
      C * ‖m + d‖ ^ 3 + (1 / 2) * C * (2 * ‖m‖ * ‖d‖ + ‖d‖ ^ 2) := by
  have hT := QuantumZipper.Dynkin.taylor2_bound hF hC hLip x (m + d)
  rw [QuantumZipper.Dynkin.iteratedFDeriv_two_vec] at hT
  set B := fderiv ℝ (fderiv ℝ F) x
  have hlin : mainTerm F x d A + martTerm F x m A =
      fderiv ℝ F x (m + d) + (1 / 2) * B m m := by
    rw [clm_apply_eq_sum (fderiv ℝ F x), bilin_apply_eq_sum B m m]
    simp only [mainTerm, martTerm, D1, D2, B, Pi.add_apply]
    have h1 : ∑ i, (m i + d i) * fderiv ℝ F x (e i) =
        ∑ i, d i * fderiv ℝ F x (e i) + ∑ i, m i * fderiv ℝ F x (e i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ F) x (e i) (e j) +
        ∑ i, ∑ j, fderiv ℝ (fderiv ℝ F) x (e i) (e j) * (m i * m j - A i j) =
        ∑ i, ∑ j, m i * m j * fderiv ℝ (fderiv ℝ F) x (e i) (e j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    linear_combination (1 / 2) * h2
  have hquad : B (m + d) (m + d) - B m m = B m d + B d m + B d d := by
    simp only [map_add, ContinuousLinearMap.add_apply]; ring
  have hcross : |B m d + B d m + B d d| ≤ C * (2 * ‖m‖ * ‖d‖ + ‖d‖ ^ 2) := by
    have h1 := abs_bilin_le B m d
    have h2 := abs_bilin_le B d m
    have h3 := abs_bilin_le B d d
    have hB := hD2 x
    have hm := norm_nonneg m
    have hd := norm_nonneg d
    have e1 : ‖B‖ * ‖m‖ * ‖d‖ ≤ C * ‖m‖ * ‖d‖ := by gcongr
    have e2 : ‖B‖ * ‖d‖ * ‖m‖ ≤ C * ‖m‖ * ‖d‖ := by nlinarith [mul_nonneg hm hd]
    have e3 : ‖B‖ * ‖d‖ * ‖d‖ ≤ C * ‖d‖ ^ 2 := by nlinarith [mul_nonneg hd hd]
    calc |B m d + B d m + B d d| ≤ |B m d| + |B d m| + |B d d| := abs_add_three _ _ _
      _ ≤ C * (2 * ‖m‖ * ‖d‖ + ‖d‖ ^ 2) := by nlinarith
  have heq : F (x + (m + d)) - F x - mainTerm F x d A - martTerm F x m A =
      (F (x + (m + d)) - F x - fderiv ℝ F x (m + d) - (1 / 2) * B (m + d) (m + d)) +
        (1 / 2) * (B m d + B d m + B d d) := by
    rw [← hquad]; linear_combination -hlin
  rw [heq]
  calc _ ≤ |F (x + (m + d)) - F x - fderiv ℝ F x (m + d) - (1 / 2) * B (m + d) (m + d)| +
        |(1 / 2) * (B m d + B d m + B d d)| := abs_add_le _ _
    _ ≤ C * ‖m + d‖ ^ 3 + (1 / 2) * (C * (2 * ‖m‖ * ‖d‖ + ‖d‖ ^ 2)) := by
        have h2 : |(1 / 2) * (B m d + B d m + B d d)| ≤
            (1 / 2) * (C * (2 * ‖m‖ * ‖d‖ + ‖d‖ ^ 2)) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact mul_le_mul_of_nonneg_left hcross (by norm_num)
        exact add_le_add hT h2
    _ = _ := by ring

theorem add_cube_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [sq_nonneg (a - b), mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)]

end IGBlueprint.Lib.Semimart
