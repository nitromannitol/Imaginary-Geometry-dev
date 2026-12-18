import IGBlueprint.Lib.N21_1PairExtendedDrift
import IGBlueprint.Lib.N21_1PairData

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Real
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

variable {q μ l r : ℝ}

/-- The bounded regular parts add a uniform error to the total
variation domination by the extended width density. -/
def extendedPcB (q μ l r : ℝ) : ℝ := pcA l r*10+10+4*extendedK q μ l r

theorem extendedPcB_nonneg (q μ l r : ℝ) : 0 ≤ extendedPcB q μ l r := by
  unfold extendedPcB
  have := pcA_nonneg l r
  have := extendedK_nonneg q μ l r
  positivity

theorem extended_gs_le {R : ℝ → ℝ} (hRb : ∀ x, |R x| ≤ 5) {x₁ x₂ y₁ y₂ : ℝ} (W₁ W₂ : ℝ) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    |extendedσ q μ l r R x₁ x₂ y₁ y₂| + |extendedμ q μ l r R x₁ x₂ y₁ y₂| +
      |sgnDens (x₁ - x₂) (extendedDx q μ l r R x₁ y₁ - extendedDx q μ l r R x₂ y₂)| +
      |sgnDens (y₁ - y₂) (extendedDy q μ l r R x₁ y₁ - extendedDy q μ l r R x₂ y₂)| +
      |sgnDens (W₁ - W₂) (extendedDW q μ l r R x₁ y₁ - extendedDW q μ l r R x₂ y₂)| ≤
    pcA l r * extendedσ q μ l r R x₁ x₂ y₁ y₂ + extendedPcB q μ l r := by
  have px₁ := hx₁; have px₂ := hx₂; have py₁ := hy₁; have py₂ := hy₂
  have hn : ∀ c : ℝ, 0 ≤ |c| := fun c => abs_nonneg c
  have hextendedKe : extendedK q μ l r = |q * μ| + 51 * (|1 + r / 2| + |1 + l / 2| + |l / 2| + |r / 2|) + 10 :=
    rfl
  have hextendedKn : 10 * (|1 + r / 2| + |l / 2|) ≤ extendedK q μ l r ∧
      10 * (|1 + l / 2| + |r / 2|) ≤ extendedK q μ l r ∧ 10 * (|r / 2| + |l / 2|) ≤ extendedK q μ l r ∧
      |q * μ| + (|1 + r / 2| + |l / 2|) * 10 ≤ extendedK q μ l r := by
    rw [hextendedKe]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hn (q * μ), hn (1 + r / 2), hn (1 + l / 2), hn (l / 2),
      hn (r / 2)]
  obtain ⟨hK1, hK2, hK3, hK4⟩ := hextendedKn
  set h := 1 / (x₁ * x₂) with hhd
  set k := 1 / (y₁ * y₂) with hkd
  have hh : 0 < h := by positivity
  have hk : 0 < k := by positivity
  set A := 2 * ((x₁ + x₂) / 2) * h with hAd
  set B := 2 * ((y₁ + y₂) / 2) * k with hBd
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  set Ab := |2 + r| + |2 + l| + |l| + |r| + 1 with hAb
  have hAbA : |2 + r| + |l| ≤ Ab ∧ |2 + l| + |r| ≤ Ab ∧ |r| + |l| ≤ Ab ∧ |2 + r| ≤ Ab ∧
      |l| ≤ Ab := by
    rw [hAb]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hn (2 + r), hn (2 + l), hn l, hn r]
  obtain ⟨hab1, hab2, hab3, hab4, hab5⟩ := hAbA
  have hsum := abs_add4_le (hRb x₁) (hRb x₂) (hRb y₁) (hRb y₂)
  have hσ := extendedσ_eq (R := R) (q := q) (μ := μ) (l := l) (r := r) x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne'
    py₂.ne'
  rw [← hhd, ← hkd] at hσ
  have hσlo : A + B - 10 ≤ extendedσ q μ l r R x₁ x₂ y₁ y₂ := by
    rw [hσ]; have := neg_abs_le (R x₁ + R x₂ + R y₁ + R y₂); linarith
  have hσab : |extendedσ q μ l r R x₁ x₂ y₁ y₂| ≤ A + B + 10 := by
    rw [hσ]
    calc |A + B + (R x₁ + R x₂ + R y₁ + R y₂) / 2|
        ≤ |A + B| + |(R x₁ + R x₂ + R y₁ + R y₂) / 2| := abs_add_le _ _
      _ ≤ A + B + 10 := by
          rw [abs_of_nonneg (by linarith), abs_div, abs_two]; linarith
  have hsplit : Ab * (A + B) = Ab * A + Ab * B := by ring
  -- the mean gap drift
  have hμ : |extendedμ q μ l r R x₁ x₂ y₁ y₂| ≤ Ab * (A + B) + extendedK q μ l r := by
    have e := extendedμ_eq (R := R) (q := q) (μ := μ) (l := l) (r := r) x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne'
      py₂.ne'
    rw [← hhd, ← hkd] at e
    rw [e]
    have h1 : |(2 + r) * ((x₁ + x₂) / 2) * h| ≤ |2 + r| * A := by
      rw [show (2 + r) * ((x₁ + x₂) / 2) * h = (2 + r) * (A / 2) by rw [hAd]; ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ A / 2)]
      exact mul_le_mul_of_nonneg_left (by linarith) (hn _)
    have h2 : |l * ((y₁ + y₂) / 2) * k| ≤ |l| * B := by
      rw [show l * ((y₁ + y₂) / 2) * k = l * (B / 2) by rw [hBd]; ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ B / 2)]
      exact mul_le_mul_of_nonneg_left (by linarith) (hn _)
    have h4 : |q * μ + ((1 + r / 2) * (R x₁ + R x₂) - l / 2 * (R y₁ + R y₂)) / 2| ≤
        |q * μ| + (|1 + r / 2| + |l / 2|) * 10 := by
      have h3 : |(1 + r / 2) * (R x₁ + R x₂) - l / 2 * (R y₁ + R y₂)| ≤
          (|1 + r / 2| + |l / 2|) * 10 :=
        abs_comb_le ((abs_add_le _ _).trans (by linarith [hRb x₁, hRb x₂]))
          ((abs_add_le _ _).trans (by linarith [hRb y₁, hRb y₂]))
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_two]
      linarith [hn ((1 + r / 2) * (R x₁ + R x₂) - l / 2 * (R y₁ + R y₂))]
    have h5 : |2 + r| * A ≤ Ab * A := mul_le_mul_of_nonneg_right hab4 hA0
    have h6 : |l| * B ≤ Ab * B := mul_le_mul_of_nonneg_right hab5 hB0
    calc _ ≤ |(2 + r) * ((x₁ + x₂) / 2) * h - l * ((y₁ + y₂) / 2) * k| +
          |q * μ + ((1 + r / 2) * (R x₁ + R x₂) - l / 2 * (R y₁ + R y₂)) / 2| :=
          abs_add_le _ _
      _ ≤ (|2 + r| * A + |l| * B) + (|q * μ| + (|1 + r / 2| + |l / 2|) * 10) :=
          add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h4
      _ ≤ Ab * (A + B) + extendedK q μ l r := by linarith
  -- the three difference densities
  have hxA : |h * (x₁ - x₂)| ≤ A := by
    have := abs_mul_sub_le px₁ px₂
    rwa [← hhd, ← hAd] at this
  have hyB : |k * (y₁ - y₂)| ≤ B := by
    have := abs_mul_sub_le py₁ py₂
    rwa [← hkd, ← hBd] at this
  have hrx : |R x₁-R x₂| ≤ 10 := (abs_sub _ _).trans (by linarith [hRb x₁,hRb x₂])
  have hry : |R y₁-R y₂| ≤ 10 := (abs_sub _ _).trans (by linarith [hRb y₁,hRb y₂])
  have hrem : ∀ a b : ℝ, |a * (R x₁ - R x₂) - b * (R y₁ - R y₂)| ≤ (|a| + |b|) * 10 := by
    intro a b
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e1 : |a| * |R x₁ - R x₂| ≤ |a| * 10 := mul_le_mul_of_nonneg_left (by linarith) (hn a)
    have e2 : |b| * |R y₁ - R y₂| ≤ |b| * 10 := mul_le_mul_of_nonneg_left (by linarith) (hn b)
    linarith
  have hlin : ∀ a b : ℝ, |a * h * (x₁ - x₂) + b * k * (y₁ - y₂)| ≤ (|a| + |b|) * (A + B) := by
    intro a b
    refine (abs_add_le _ _).trans ?_
    rw [show a * h * (x₁ - x₂) = a * (h * (x₁ - x₂)) by ring,
      show b * k * (y₁ - y₂) = b * (k * (y₁ - y₂)) by ring, abs_mul a, abs_mul b]
    have e1 : |a| * |h * (x₁ - x₂)| ≤ |a| * A := mul_le_mul_of_nonneg_left hxA (hn a)
    have e2 : |b| * |k * (y₁ - y₂)| ≤ |b| * B := mul_le_mul_of_nonneg_left hyB (hn b)
    have e3 : (|a| + |b|) * (A + B) = |a| * A + |b| * B + (|a| * B + |b| * A) := by ring
    have e4 : 0 ≤ |a| * B := mul_nonneg (hn a) hB0
    have e5 : 0 ≤ |b| * A := mul_nonneg (hn b) hA0
    linarith
  have hAB0 : 0 ≤ A + B := by linarith
  have hdx : |extendedDx q μ l r R x₁ y₁ - extendedDx q μ l r R x₂ y₂| ≤ Ab * (A + B) + extendedK q μ l r := by
    rw [extendedDx_sub x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hhd, ← hkd]
    have e1 := hlin (-(2 + r)) l
    have e2 := hrem (1 + r / 2) (l / 2)
    rw [abs_neg] at e1
    have e3 : (|2 + r| + |l|) * (A + B) ≤ Ab * (A + B) := mul_le_mul_of_nonneg_right hab1 hAB0
    calc _ ≤ |-(2 + r) * h * (x₁ - x₂) + l * k * (y₁ - y₂)| +
          |(1 + r / 2) * (R x₁ - R x₂) - l / 2 * (R y₁ - R y₂)| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hdy : |extendedDy q μ l r R x₁ y₁ - extendedDy q μ l r R x₂ y₂| ≤ Ab * (A + B) + extendedK q μ l r := by
    rw [extendedDy_sub x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hhd, ← hkd]
    have e : -(2 + l) * k * (y₁ - y₂) + r * h * (x₁ - x₂) +
        ((1 + l / 2) * (R y₁ - R y₂) - r / 2 * (R x₁ - R x₂)) =
        (r * h * (x₁ - x₂) + -(2 + l) * k * (y₁ - y₂)) +
        -((r / 2) * (R x₁ - R x₂) - (1 + l / 2) * (R y₁ - R y₂)) := by ring
    rw [e]
    have e1 := hlin r (-(2 + l))
    have e2 := hrem (r / 2) (1 + l / 2)
    rw [abs_neg] at e1
    have e3 : (|r| + |2 + l|) * (A + B) ≤ Ab * (A + B) :=
      mul_le_mul_of_nonneg_right (by linarith) hAB0
    calc _ ≤ |r * h * (x₁ - x₂) + -(2 + l) * k * (y₁ - y₂)| +
          |-((r / 2) * (R x₁ - R x₂) - (1 + l / 2) * (R y₁ - R y₂))| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; linarith
  have hdW : |extendedDW q μ l r R x₁ y₁ - extendedDW q μ l r R x₂ y₂| ≤ Ab * (A + B) + extendedK q μ l r := by
    rw [extendedDW_sub x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hhd, ← hkd]
    have e1 := hlin (-r) l
    have e2 := hrem (r / 2) (l / 2)
    rw [abs_neg] at e1
    have e3 : (|r| + |l|) * (A + B) ≤ Ab * (A + B) := mul_le_mul_of_nonneg_right hab3 hAB0
    calc _ ≤ |-r * h * (x₁ - x₂) + l * k * (y₁ - y₂)| +
          |r / 2 * (R x₁ - R x₂) - l / 2 * (R y₁ - R y₂)| := abs_add_le _ _
      _ ≤ _ := by linarith
  have h1 := (abs_sgnDens_le (x₁ - x₂) _).trans hdx
  have h2 := (abs_sgnDens_le (y₁ - y₂) _).trans hdy
  have h3 := (abs_sgnDens_le (W₁ - W₂) _).trans hdW
  have hc : pcA l r * (A + B - 10) = (A + B) + 4 * (Ab * (A + B)) - 10 * pcA l r := by
    unfold pcA; rw [← hAb]; ring
  have hc2 : pcA l r * (A + B - 10) ≤ pcA l r * extendedσ q μ l r R x₁ x₂ y₁ y₂ :=
    mul_le_mul_of_nonneg_left hσlo (pcA_nonneg l r)
  have hcB : extendedPcB q μ l r = pcA l r * 10 + 10 + 4 * extendedK q μ l r := rfl
  linarith

end IGBlueprint.Lib.N21_1Pair
