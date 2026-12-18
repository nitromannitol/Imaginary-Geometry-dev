import IGBlueprint.Lib.N21_1Pair
import IGBlueprint.Lib.StrongSupB
import IGBlueprint.Lib.SemimartStop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-! # Node 21.1: comparison data for two pair solutions (answer 021-strong, sections 1–2)

`PairPaths`: two solutions of the pair equations (the gaps `x_i, y_i ≥ 0` and drivers `W_i` of
`gapX_eq`, `gapY_eq`, `drive_eq`) driven by the same martingale `M` from time `0`, path by path.

`PairPaths.toPairData`: stopped at the exit `pairExit` from the open region where all gaps are
below `π`, the gaps are `δ'`-close relative to the mean width `S`, `S > m`, `|M| < N` and
`|ΔW| < N` (and at a given stopping time `ξ ≤ T`), they form `PairData` with the constant
`K₀ q μ l r` and the weights of a `Wts r l`. The variation bound uses `∫ σ = ΔS ≤ 2π` and the
domination of all densities by `σ` (`gs_le`).

`condExp_D_le`: the stopped expectation inequality `E[D(t ∧ τ) | 𝓕₀] ≤ e^{K t} D(0)`. -/

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW IGBlueprint.Lib.PathAC IGBlueprint.Lib.Semimart

/-! ### Densities from time zero -/

/-- The density extended by zero to the left of `0` (and at `0`). -/
def posDens (g : ℝ → ℝ) (v : ℝ) : ℝ := if 0 < v then g v else 0

theorem intervalIntegrable_posDens {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable g volume 0 t) (a b : ℝ) :
    IntervalIntegrable (posDens g) volume a b := by
  set c := |a| + |b| with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : IntervalIntegrable (posDens g) volume 0 c :=
    (hg c hc0).congr fun v hv => by
      rw [uIoc_of_le hc0] at hv
      exact (if_pos hv.1).symm
  have h2 : IntervalIntegrable (posDens g) volume (-c) 0 :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun v hv => by
      rw [uIoc_of_le (by linarith)] at hv
      exact (if_neg (not_lt.2 hv.2)).symm
  refine (h2.trans h1).mono_set ?_
  rw [uIcc_of_le (by linarith : -c ≤ c)]
  exact uIcc_subset_Icc ⟨by linarith [neg_abs_le a, abs_nonneg b], by
    linarith [le_abs_self a, abs_nonneg b]⟩ ⟨by linarith [neg_abs_le b, abs_nonneg a], by
    linarith [le_abs_self b, abs_nonneg a]⟩

theorem integral_posDens (g : ℝ → ℝ) (t : ℝ) :
    ∫ v in (0 : ℝ)..t, posDens g v = ∫ v in (0 : ℝ)..(max t 0), g v := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun v hv => ?_)
    rw [uIoc_of_le ht] at hv
    exact if_pos hv.1
  · rw [max_eq_right ht, intervalIntegral.integral_same, intervalIntegral.integral_symm,
      neg_eq_zero, intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
        (Eventually.of_forall fun v hv => ?_)]
    · simp
    · rw [uIoc_of_le ht] at hv
      exact if_neg (not_lt.2 hv.2)

theorem toNNReal_min_nn (v : ℝ) (τ : ℝ≥0) : (min v τ).toNNReal = min v.toNNReal τ := by
  rw [Monotone.map_min (fun _ _ h => Real.toNNReal_le_toNNReal h), Real.toNNReal_coe]

theorem min_toNNReal_of_lt {v : ℝ} {τ : ℝ≥0} (h : v < τ) : min v.toNNReal τ = v.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.2 h.le)

/-- **A path with a density from time `0`, stopped at `τ`, is a primitive.** -/
theorem isPrim_stopPath {F : ℝ≥0 → ℝ} {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable g volume 0 t)
    (hF : ∀ t : ℝ≥0, F t = F 0 + ∫ v in (0 : ℝ)..t, g v) (τ : ℝ≥0) :
    IsPrim (fun v : ℝ => F (min v.toNNReal τ)) (cutAt τ (posDens g)) := by
  have h1 : IsPrim (fun v : ℝ => F v.toNNReal) (posDens g) := fun a b => by
    refine ⟨intervalIntegrable_posDens hg a b, ?_⟩
    show F b.toNNReal - F a.toNNReal = _
    rw [← intervalIntegral.integral_interval_sub_left (intervalIntegrable_posDens hg 0 b)
      (intervalIntegrable_posDens hg 0 a), integral_posDens, integral_posDens,
      hF b.toNNReal, hF a.toNNReal, Real.coe_toNNReal', Real.coe_toNNReal']
    ring
  refine (h1.stop τ).congr (fun v => ?_) (fun v => rfl)
  show F (min v τ).toNNReal = _
  rw [toNNReal_min_nn]

/-! ### Domination of the densities by the width density -/

variable {q μ l r : ℝ}

/-- The slope constant of the domination. -/
def pcA (l r : ℝ) : ℝ := 1 + 4 * (|2 + r| + |2 + l| + |l| + |r| + 1)

/-- The constant of the domination. -/
def pcB (q μ l r : ℝ) : ℝ := pcA l r * 10 + 10 + 4 * K₀ q μ l r

theorem pcA_nonneg (l r : ℝ) : 0 ≤ pcA l r := by unfold pcA; positivity

theorem pcB_nonneg (q μ l r : ℝ) : 0 ≤ pcB q μ l r := by
  unfold pcB; have := pcA_nonneg l r; have := K₀_nonneg q μ l r; positivity

theorem abs_sgnDens_le (Δ c : ℝ) : |sgnDens Δ c| ≤ |c| := by
  unfold sgnDens
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_sign_le Δ)

theorem abs_sub_le_pi {a b : ℝ} (ha : a ∈ Ioc 0 π) (hb : b ∈ Ioc 0 π) : |a - b| ≤ π :=
  abs_sub_le_of_nonneg_of_le ha.1.le ha.2 hb.1.le hb.2

theorem abs_cr_sub_le_pi {a b : ℝ} (ha : a ∈ Ioc 0 π) (hb : b ∈ Ioc 0 π) :
    |cr a - cr b| ≤ π :=
  (abs_cr_sub_le ha hb).trans (abs_sub_le_pi ha hb)

/-- `|a - b| / (a b) ≤ (a + b)/(a b)`. -/
theorem abs_mul_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |1 / (a * b) * (a - b)| ≤ 2 * ((a + b) / 2) * (1 / (a * b)) := by
  have hp : 0 < 1 / (a * b) := by positivity
  rw [abs_mul, abs_of_pos hp]
  have : |a - b| ≤ a + b := abs_sub_le_of_nonneg_of_le ha.le (by linarith) hb.le (by linarith)
  nlinarith

/-- **All densities are dominated by the width density** inside the window. -/
theorem gs_le {x₁ x₂ y₁ y₂ : ℝ} (W₁ W₂ : ℝ) (hx₁ : x₁ ∈ Ioc 0 π) (hx₂ : x₂ ∈ Ioc 0 π)
    (hy₁ : y₁ ∈ Ioc 0 π) (hy₂ : y₂ ∈ Ioc 0 π) :
    |pσ q μ l r x₁ x₂ y₁ y₂| + |pμ q μ l r x₁ x₂ y₁ y₂| +
      |sgnDens (x₁ - x₂) (twoDx q μ l r x₁ y₁ - twoDx q μ l r x₂ y₂)| +
      |sgnDens (y₁ - y₂) (twoDy q μ l r x₁ y₁ - twoDy q μ l r x₂ y₂)| +
      |sgnDens (W₁ - W₂) (twoDW q μ l r x₁ y₁ - twoDW q μ l r x₂ y₂)| ≤
    pcA l r * pσ q μ l r x₁ x₂ y₁ y₂ + pcB q μ l r := by
  have px₁ := hx₁.1; have px₂ := hx₂.1; have py₁ := hy₁.1; have py₂ := hy₂.1
  have hπ4 : π < 4 := pi_lt_four
  have hn : ∀ c : ℝ, 0 ≤ |c| := fun c => abs_nonneg c
  have hK₀e : K₀ q μ l r = |q * μ| + 10 * (|1 + r / 2| + |1 + l / 2| + |l / 2| + |r / 2|) + 10 :=
    rfl
  have hK₀n : 4 * (|1 + r / 2| + |l / 2|) ≤ K₀ q μ l r ∧
      4 * (|1 + l / 2| + |r / 2|) ≤ K₀ q μ l r ∧ 4 * (|r / 2| + |l / 2|) ≤ K₀ q μ l r ∧
      |q * μ| + (|1 + r / 2| + |l / 2|) * 10 ≤ K₀ q μ l r := by
    rw [hK₀e]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hn (q * μ), hn (1 + r / 2), hn (1 + l / 2), hn (l / 2),
      hn (r / 2)]
  obtain ⟨hK1, hK2, hK3, hK4⟩ := hK₀n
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
  have hcr : ∀ a ∈ Ioc 0 π, |cr a| ≤ 5 := fun a ha => abs_cr_le ha
  have hsum := abs_add4_le (hcr _ hx₁) (hcr _ hx₂) (hcr _ hy₁) (hcr _ hy₂)
  have hσ := pσ_eq (q := q) (μ := μ) (l := l) (r := r) x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne'
    py₂.ne'
  rw [← hhd, ← hkd] at hσ
  have hσlo : A + B - 10 ≤ pσ q μ l r x₁ x₂ y₁ y₂ := by
    rw [hσ]; have := neg_abs_le (cr x₁ + cr x₂ + cr y₁ + cr y₂); linarith
  have hσab : |pσ q μ l r x₁ x₂ y₁ y₂| ≤ A + B + 10 := by
    rw [hσ]
    calc |A + B + (cr x₁ + cr x₂ + cr y₁ + cr y₂) / 2|
        ≤ |A + B| + |(cr x₁ + cr x₂ + cr y₁ + cr y₂) / 2| := abs_add_le _ _
      _ ≤ A + B + 10 := by
          rw [abs_of_nonneg (by linarith), abs_div, abs_two]; linarith
  have hsplit : Ab * (A + B) = Ab * A + Ab * B := by ring
  -- the mean gap drift
  have hμ : |pμ q μ l r x₁ x₂ y₁ y₂| ≤ Ab * (A + B) + K₀ q μ l r := by
    have e := pμ_eq (q := q) (μ := μ) (l := l) (r := r) x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne'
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
    have h4 : |q * μ + ((1 + r / 2) * (cr x₁ + cr x₂) - l / 2 * (cr y₁ + cr y₂)) / 2| ≤
        |q * μ| + (|1 + r / 2| + |l / 2|) * 10 := by
      have h3 : |(1 + r / 2) * (cr x₁ + cr x₂) - l / 2 * (cr y₁ + cr y₂)| ≤
          (|1 + r / 2| + |l / 2|) * 10 :=
        abs_comb_le ((abs_add_le _ _).trans (by linarith [hcr _ hx₁, hcr _ hx₂]))
          ((abs_add_le _ _).trans (by linarith [hcr _ hy₁, hcr _ hy₂]))
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_two]
      linarith [hn ((1 + r / 2) * (cr x₁ + cr x₂) - l / 2 * (cr y₁ + cr y₂))]
    have h5 : |2 + r| * A ≤ Ab * A := mul_le_mul_of_nonneg_right hab4 hA0
    have h6 : |l| * B ≤ Ab * B := mul_le_mul_of_nonneg_right hab5 hB0
    calc _ ≤ |(2 + r) * ((x₁ + x₂) / 2) * h - l * ((y₁ + y₂) / 2) * k| +
          |q * μ + ((1 + r / 2) * (cr x₁ + cr x₂) - l / 2 * (cr y₁ + cr y₂)) / 2| :=
          abs_add_le _ _
      _ ≤ (|2 + r| * A + |l| * B) + (|q * μ| + (|1 + r / 2| + |l / 2|) * 10) :=
          add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h4
      _ ≤ Ab * (A + B) + K₀ q μ l r := by linarith
  -- the three difference densities
  have hxA : |h * (x₁ - x₂)| ≤ A := by
    have := abs_mul_sub_le px₁ px₂
    rwa [← hhd, ← hAd] at this
  have hyB : |k * (y₁ - y₂)| ≤ B := by
    have := abs_mul_sub_le py₁ py₂
    rwa [← hkd, ← hBd] at this
  have hrx := abs_cr_sub_le_pi hx₁ hx₂
  have hry := abs_cr_sub_le_pi hy₁ hy₂
  have hrem : ∀ a b : ℝ, |a * (cr x₁ - cr x₂) - b * (cr y₁ - cr y₂)| ≤ (|a| + |b|) * 4 := by
    intro a b
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e1 : |a| * |cr x₁ - cr x₂| ≤ |a| * 4 := mul_le_mul_of_nonneg_left (by linarith) (hn a)
    have e2 : |b| * |cr y₁ - cr y₂| ≤ |b| * 4 := mul_le_mul_of_nonneg_left (by linarith) (hn b)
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
  have hdx : |twoDx q μ l r x₁ y₁ - twoDx q μ l r x₂ y₂| ≤ Ab * (A + B) + K₀ q μ l r := by
    rw [dx_sub x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hhd, ← hkd]
    have e1 := hlin (-(2 + r)) l
    have e2 := hrem (1 + r / 2) (l / 2)
    rw [abs_neg] at e1
    have e3 : (|2 + r| + |l|) * (A + B) ≤ Ab * (A + B) := mul_le_mul_of_nonneg_right hab1 hAB0
    calc _ ≤ |-(2 + r) * h * (x₁ - x₂) + l * k * (y₁ - y₂)| +
          |(1 + r / 2) * (cr x₁ - cr x₂) - l / 2 * (cr y₁ - cr y₂)| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hdy : |twoDy q μ l r x₁ y₁ - twoDy q μ l r x₂ y₂| ≤ Ab * (A + B) + K₀ q μ l r := by
    rw [dy_sub x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hhd, ← hkd]
    have e : -(2 + l) * k * (y₁ - y₂) + r * h * (x₁ - x₂) +
        ((1 + l / 2) * (cr y₁ - cr y₂) - r / 2 * (cr x₁ - cr x₂)) =
        (r * h * (x₁ - x₂) + -(2 + l) * k * (y₁ - y₂)) +
        -((r / 2) * (cr x₁ - cr x₂) - (1 + l / 2) * (cr y₁ - cr y₂)) := by ring
    rw [e]
    have e1 := hlin r (-(2 + l))
    have e2 := hrem (r / 2) (1 + l / 2)
    rw [abs_neg] at e1
    have e3 : (|r| + |2 + l|) * (A + B) ≤ Ab * (A + B) :=
      mul_le_mul_of_nonneg_right (by linarith) hAB0
    calc _ ≤ |r * h * (x₁ - x₂) + -(2 + l) * k * (y₁ - y₂)| +
          |-((r / 2) * (cr x₁ - cr x₂) - (1 + l / 2) * (cr y₁ - cr y₂))| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; linarith
  have hdW : |twoDW q μ l r x₁ y₁ - twoDW q μ l r x₂ y₂| ≤ Ab * (A + B) + K₀ q μ l r := by
    rw [dW_sub x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hhd, ← hkd]
    have e1 := hlin (-r) l
    have e2 := hrem (r / 2) (l / 2)
    rw [abs_neg] at e1
    have e3 : (|r| + |l|) * (A + B) ≤ Ab * (A + B) := mul_le_mul_of_nonneg_right hab3 hAB0
    calc _ ≤ |-r * h * (x₁ - x₂) + l * k * (y₁ - y₂)| +
          |r / 2 * (cr x₁ - cr x₂) - l / 2 * (cr y₁ - cr y₂)| := abs_add_le _ _
      _ ≤ _ := by linarith
  have h1 := (abs_sgnDens_le (x₁ - x₂) _).trans hdx
  have h2 := (abs_sgnDens_le (y₁ - y₂) _).trans hdy
  have h3 := (abs_sgnDens_le (W₁ - W₂) _).trans hdW
  have hc : pcA l r * (A + B - 10) = (A + B) + 4 * (Ab * (A + B)) - 10 * pcA l r := by
    unfold pcA; rw [← hAb]; ring
  have hc2 : pcA l r * (A + B - 10) ≤ pcA l r * pσ q μ l r x₁ x₂ y₁ y₂ :=
    mul_le_mul_of_nonneg_left hσlo (pcA_nonneg l r)
  have hcB : pcB q μ l r = pcA l r * 10 + 10 + 4 * K₀ q μ l r := rfl
  linarith

/-! ### Two pair solutions driven by the same martingale -/

section Pair

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- **Two pair solutions driven by the same martingale** `M` (for the radial pair from a time
`a`, `M = √q (B_{a+·} − B_a)`): continuous adapted gaps `x_i, y_i ≥ 0` and drivers `W_i`, with
zero occupation of `0`, solving the equations of `gapX_eq`, `gapY_eq`, `drive_eq` from time `0`
for every sample. -/
structure PairPaths (q μ l r : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (M x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → Ω → ℝ) : Prop where
  mart : Martingale M 𝓕 P
  M_zero : ∀ ω, M 0 ω = 0
  cont : ∀ ω, Continuous (fun t => M t ω) ∧ Continuous (fun t => x₁ t ω) ∧
    Continuous (fun t => x₂ t ω) ∧ Continuous (fun t => y₁ t ω) ∧ Continuous (fun t => y₂ t ω) ∧
    Continuous (fun t => W₁ t ω) ∧ Continuous (fun t => W₂ t ω)
  ad : StronglyAdapted 𝓕 x₁ ∧ StronglyAdapted 𝓕 x₂ ∧ StronglyAdapted 𝓕 y₁ ∧
    StronglyAdapted 𝓕 y₂ ∧ StronglyAdapted 𝓕 W₁ ∧ StronglyAdapted 𝓕 W₂
  nonneg : ∀ t ω, 0 ≤ x₁ t ω ∧ 0 ≤ x₂ t ω ∧ 0 ≤ y₁ t ω ∧ 0 ≤ y₂ t ω
  occ : ∀ ω, ∀ᵐ v : ℝ, 0 < v →
    rp x₁ ω v ≠ 0 ∧ rp x₂ ω v ≠ 0 ∧ rp y₁ ω v ≠ 0 ∧ rp y₂ ω v ≠ 0
  int : ∀ ω (t : ℝ), 0 ≤ t →
    IntervalIntegrable (fun v => twoDx q μ l r (rp x₁ ω v) (rp y₁ ω v)) volume 0 t ∧
    IntervalIntegrable (fun v => twoDx q μ l r (rp x₂ ω v) (rp y₂ ω v)) volume 0 t ∧
    IntervalIntegrable (fun v => twoDy q μ l r (rp x₁ ω v) (rp y₁ ω v)) volume 0 t ∧
    IntervalIntegrable (fun v => twoDy q μ l r (rp x₂ ω v) (rp y₂ ω v)) volume 0 t ∧
    IntervalIntegrable (fun v => twoDW q μ l r (rp x₁ ω v) (rp y₁ ω v)) volume 0 t ∧
    IntervalIntegrable (fun v => twoDW q μ l r (rp x₂ ω v) (rp y₂ ω v)) volume 0 t
  x₁_eq : ∀ t ω, x₁ t ω = x₁ 0 ω + M t ω +
    ∫ v in (0 : ℝ)..t, twoDx q μ l r (rp x₁ ω v) (rp y₁ ω v)
  x₂_eq : ∀ t ω, x₂ t ω = x₂ 0 ω + M t ω +
    ∫ v in (0 : ℝ)..t, twoDx q μ l r (rp x₂ ω v) (rp y₂ ω v)
  y₁_eq : ∀ t ω, y₁ t ω = y₁ 0 ω - M t ω +
    ∫ v in (0 : ℝ)..t, twoDy q μ l r (rp x₁ ω v) (rp y₁ ω v)
  y₂_eq : ∀ t ω, y₂ t ω = y₂ 0 ω - M t ω +
    ∫ v in (0 : ℝ)..t, twoDy q μ l r (rp x₂ ω v) (rp y₂ ω v)
  W₁_eq : ∀ t ω, W₁ t ω = W₁ 0 ω + M t ω +
    ∫ v in (0 : ℝ)..t, twoDW q μ l r (rp x₁ ω v) (rp y₁ ω v)
  W₂_eq : ∀ t ω, W₂ t ω = W₂ 0 ω + M t ω +
    ∫ v in (0 : ℝ)..t, twoDW q μ l r (rp x₂ ω v) (rp y₂ ω v)

/-- The state seen by the exit time. -/
def pairSt (M x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (x₁ t ω, x₂ t ω, y₁ t ω, y₂ t ω, M t ω, W₁ t ω - W₂ t ω)

/-- The open comparison window. -/
def regO (δ' m N : ℝ) : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 < π ∧ p.2.1 < π ∧ p.2.2.1 < π ∧ p.2.2.2.1 < π ∧
    |p.1 - p.2.1| + |p.2.2.1 - p.2.2.2.1| < δ' * pS p.1 p.2.1 p.2.2.1 p.2.2.2.1 ∧
    m < pS p.1 p.2.1 p.2.2.1 p.2.2.2.1 ∧ |p.2.2.2.2.1| < N ∧ |p.2.2.2.2.2| < N}

/-- Its closed version. -/
def regK (δ' m N : ℝ) : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 ≤ π ∧ p.2.1 ≤ π ∧ p.2.2.1 ≤ π ∧ p.2.2.2.1 ≤ π ∧
    |p.1 - p.2.1| + |p.2.2.1 - p.2.2.2.1| ≤ δ' * pS p.1 p.2.1 p.2.2.1 p.2.2.2.1 ∧
    m ≤ pS p.1 p.2.1 p.2.2.1 p.2.2.2.1 ∧ |p.2.2.2.2.1| ≤ N ∧ |p.2.2.2.2.2| ≤ N}

theorem isOpen_regO (δ' m N : ℝ) : IsOpen (regO δ' m N) := by
  simp only [regO, Set.ofPred_and]
  unfold pS
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

theorem isClosed_regK (δ' m N : ℝ) : IsClosed (regK δ' m N) := by
  simp only [regK, Set.ofPred_and]
  unfold pS
  repeat' apply IsClosed.inter
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

theorem regO_subset_regK (δ' m N : ℝ) : regO δ' m N ⊆ regK δ' m N :=
  fun _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le, h7.le, h8.le⟩

/-- **The comparison exit**: the first exit from the window before `T`, or `ξ`. -/
def pairExit (M x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → Ω → ℝ) (δ' m N : ℝ) (T : ℝ≥0) (ξ : Ω → ℝ≥0)
    (ω : Ω) : ℝ≥0 :=
  min (hittingBtwn (pairSt M x₁ x₂ y₁ y₂ W₁ W₂) (regO δ' m N)ᶜ 0 T ω) (ξ ω)

/-- The separation constant of `cond_pair`. -/
def pairδ (q μ : ℝ) {l r : ℝ} (w : Wts r l) : ℝ :=
  Classical.choose (cond_pair (q := q) (μ := μ) w)

theorem pairδ_pos (q μ : ℝ) {l r : ℝ} (w : Wts r l) : 0 < pairδ q μ w :=
  (Classical.choose_spec (cond_pair (q := q) (μ := μ) w)).1

theorem pairδ_spec (q μ : ℝ) {l r : ℝ} (w : Wts r l) :
    ∀ x₁ x₂ y₁ y₂ W₁ W₂ : ℝ, x₁ ∈ Ioc 0 π → x₂ ∈ Ioc 0 π → y₁ ∈ Ioc 0 π → y₂ ∈ Ioc 0 π →
      |x₁ - x₂| + |y₁ - y₂| ≤ pairδ q μ w * pS x₁ x₂ y₁ y₂ →
      w.Cond (K₀ q μ l r) (pS x₁ x₂ y₁ y₂) (pσ q μ l r x₁ x₂ y₁ y₂) ((x₁ + x₂) / 2)
        (pμ q μ l r x₁ x₂ y₁ y₂) |x₁ - x₂| |y₁ - y₂| |W₁ - W₂|
        (sgnDens (x₁ - x₂) (twoDx q μ l r x₁ y₁ - twoDx q μ l r x₂ y₂))
        (sgnDens (y₁ - y₂) (twoDy q μ l r x₁ y₁ - twoDy q μ l r x₂ y₂))
        (sgnDens (W₁ - W₂) (twoDW q μ l r x₁ y₁ - twoDW q μ l r x₂ y₂))
        (1 / (x₁ * x₂)) (1 / (y₁ * y₂)) :=
  (Classical.choose_spec (cond_pair (q := q) (μ := μ) w)).2

/-! ### The stopped comparison processes -/

/-- A process stopped at `τ`. -/
def stpP (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ := Y (min t (τ ω)) ω

/-- The stopped mean width. -/
def stpS (x₁ x₂ y₁ y₂ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  pS (x₁ (min t (τ ω)) ω) (x₂ (min t (τ ω)) ω) (y₁ (min t (τ ω)) ω) (y₂ (min t (τ ω)) ω)

/-- The stopped mean gap. -/
def stpX (x₁ x₂ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (x₁ (min t (τ ω)) ω + x₂ (min t (τ ω)) ω) / 2

/-- The stopped absolute difference. -/
def stpL (Y₁ Y₂ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  |Y₁ (min t (τ ω)) ω - Y₂ (min t (τ ω)) ω|

/-- The density of the stopped mean width. -/
def dσ (q μ l r : ℝ) (x₁ x₂ y₁ y₂ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (v : ℝ) (ω : Ω) : ℝ :=
  cutAt (τ ω) (posDens fun v => pσ q μ l r (rp x₁ ω v) (rp x₂ ω v) (rp y₁ ω v) (rp y₂ ω v)) v

/-- The drift density of the stopped mean gap. -/
def dμ (q μ l r : ℝ) (x₁ x₂ y₁ y₂ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (v : ℝ) (ω : Ω) : ℝ :=
  cutAt (τ ω) (posDens fun v => pμ q μ l r (rp x₁ ω v) (rp x₂ ω v) (rp y₁ ω v) (rp y₂ ω v)) v

/-- The density of a stopped absolute difference `|Y₁ − Y₂|` with densities `D(x₁, y₁)` and
`D(x₂, y₂)`. -/
def dℓ (D : ℝ → ℝ → ℝ) (Y₁ Y₂ x₁ x₂ y₁ y₂ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (v : ℝ) (ω : Ω) : ℝ :=
  cutAt (τ ω) (posDens fun v => sgnDens (rp Y₁ ω v - rp Y₂ ω v)
    (D (rp x₁ ω v) (rp y₁ ω v) - D (rp x₂ ω v) (rp y₂ ω v))) v

/-- The reciprocal product `1/(Y₁ Y₂)`. -/
def rprod (Y₁ Y₂ : ℝ≥0 → Ω → ℝ) (v : ℝ) (ω : Ω) : ℝ := 1 / (rp Y₁ ω v * rp Y₂ ω v)

theorem abs_dens_eq {F : ℝ≥0 → ℝ} {g : ℝ → ℝ} (τ : ℝ≥0) (v : ℝ) :
    F (min v.toNNReal τ) / |F (min v.toNNReal τ)| * cutAt τ (posDens g) v =
      cutAt τ (posDens fun v => sgnDens (F v.toNNReal) (g v)) v := by
  unfold cutAt posDens
  split_ifs with h1 h2
  · rw [min_toNNReal_of_lt h1]; rfl
  · simp
  · simp

/-- **A stopped absolute difference is a primitive.** -/
theorem isPrim_absStop {F : ℝ≥0 → ℝ} {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable g volume 0 t)
    (hF : ∀ t : ℝ≥0, F t = F 0 + ∫ v in (0 : ℝ)..t, g v) (τ : ℝ≥0) :
    IsPrim (fun v : ℝ => |F (min v.toNNReal τ)|)
      (cutAt τ (posDens fun v => sgnDens (F v.toNNReal) (g v))) :=
  (isPrim_stopPath hg hF τ).abs.congr (fun _ => rfl) (abs_dens_eq τ)

/-- The stopped comparison data requires the radial equations only up to
the common comparison stop. This version receives the stopped primitives
and all the window bounds directly, which allows a global auxiliary
continuation outside the radial window. -/
theorem pairData_of_stopped_primitives
    {M x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → Ω → ℝ} (w : Wts r l)
    {τ : Ω → ℝ≥0} {m N : ℝ} {T : ℝ≥0}
    (hm : 0 < m) (hN : π ≤ N)
    (hτs : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0))
    (hτT : ∀ ω, (τ ω : ℝ) ≤ T)
    (hK : ∀ ω (t : ℝ≥0), t ≤ τ ω → pairSt M x₁ x₂ y₁ y₂ W₁ W₂ t ω ∈ regK (pairδ q μ w) m N)
    (hO : ∀ ω (t : ℝ≥0), t < τ ω → pairSt M x₁ x₂ y₁ y₂ W₁ W₂ t ω ∈ regO (pairδ q μ w) m N)
    (hmart : Martingale M 𝓕 P)
    (had : StronglyAdapted 𝓕 x₁ ∧ StronglyAdapted 𝓕 x₂ ∧ StronglyAdapted 𝓕 y₁ ∧
      StronglyAdapted 𝓕 y₂ ∧ StronglyAdapted 𝓕 W₁ ∧ StronglyAdapted 𝓕 W₂)
    (hcont : ∀ ω, Continuous (fun t => M t ω) ∧ Continuous (fun t => x₁ t ω) ∧
      Continuous (fun t => x₂ t ω) ∧ Continuous (fun t => y₁ t ω) ∧ Continuous (fun t => y₂ t ω) ∧
      Continuous (fun t => W₁ t ω) ∧ Continuous (fun t => W₂ t ω))
    (hnonneg : ∀ t ω, t ≤ τ ω → 0 ≤ x₁ t ω ∧ 0 ≤ x₂ t ω ∧ 0 ≤ y₁ t ω ∧ 0 ≤ y₂ t ω)
    (hocc : ∀ ω, ∀ᵐ v : ℝ, 0 < v → v.toNNReal < τ ω →
      rp x₁ ω v ≠ 0 ∧ rp x₂ ω v ≠ 0 ∧ rp y₁ ω v ≠ 0 ∧ rp y₂ ω v ≠ 0)
    (hpS : ∀ ω, IsPrim (rp (stpS x₁ x₂ y₁ y₂ τ) ω) fun v => dσ q μ l r x₁ x₂ y₁ y₂ τ v ω)
    (hpX : ∀ ω, IsPrim (fun v : ℝ => (x₁ (min v.toNNReal (τ ω)) ω +
      x₂ (min v.toNNReal (τ ω)) ω) / 2 - M (min v.toNNReal (τ ω)) ω)
      fun v => dμ q μ l r x₁ x₂ y₁ y₂ τ v ω)
    (hpLx : ∀ ω, IsPrim (rp (stpL x₁ x₂ τ) ω)
      fun v => dℓ (twoDx q μ l r) x₁ x₂ x₁ x₂ y₁ y₂ τ v ω)
    (hpLy : ∀ ω, IsPrim (rp (stpL y₁ y₂ τ) ω)
      fun v => dℓ (twoDy q μ l r) y₁ y₂ x₁ x₂ y₁ y₂ τ v ω)
    (hpLz : ∀ ω, IsPrim (rp (stpL W₁ W₂ τ) ω)
      fun v => dℓ (twoDW q μ l r) W₁ W₂ x₁ x₂ y₁ y₂ τ v ω) :
    w.PairData (K₀ q μ l r) P 𝓕 τ
      (stpS x₁ x₂ y₁ y₂ τ) (stpX x₁ x₂ τ) (stpP M τ)
      (stpL x₁ x₂ τ) (stpL y₁ y₂ τ) (stpL W₁ W₂ τ)
      (dσ q μ l r x₁ x₂ y₁ y₂ τ) (dμ q μ l r x₁ x₂ y₁ y₂ τ)
      (dℓ (twoDx q μ l r) x₁ x₂ x₁ x₂ y₁ y₂ τ)
      (dℓ (twoDy q μ l r) y₁ y₂ x₁ x₂ y₁ y₂ τ)
      (dℓ (twoDW q μ l r) W₁ W₂ x₁ x₂ y₁ y₂ τ)
      (rprod x₁ x₂) (rprod y₁ y₂) m N (pcA l r * (2 * π) + pcB q μ l r * T) T := by
  have hNn : 0 ≤ N := pi_pos.le.trans hN
  -- adaptedness of the paths before stopping
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := had
  have hcmin : ∀ ω, Continuous fun t : ℝ≥0 => min t (τ ω) := fun ω =>
    continuous_id.min continuous_const
  have hL : ∀ {Y₁ Y₂ : ℝ≥0 → Ω → ℝ}, StronglyAdapted 𝓕 Y₁ → StronglyAdapted 𝓕 Y₂ →
      (∀ ω, Continuous fun t => Y₁ t ω) → (∀ ω, Continuous fun t => Y₂ t ω) →
      StronglyAdapted 𝓕 (stpL Y₁ Y₂ τ) := fun h1 h2 c1 c2 =>
    adapted_stop (Y := fun t ω => |_ - _|)
      (fun t => (continuous_abs.measurable.comp ((h1 t).measurable.sub
        (h2 t).measurable)).stronglyMeasurable) (fun ω => ((c1 ω).sub (c2 ω)).abs) hτs
  -- the bounds in the closed window
  have hB : ∀ ω (t : ℝ≥0), t ≤ τ ω → x₁ t ω ≤ π ∧ x₂ t ω ≤ π ∧ y₁ t ω ≤ π ∧ y₂ t ω ≤ π ∧
      m ≤ pS (x₁ t ω) (x₂ t ω) (y₁ t ω) (y₂ t ω) ∧ |M t ω| ≤ N ∧ |W₁ t ω - W₂ t ω| ≤ N :=
    fun ω t ht => by
      obtain ⟨k1, k2, k3, k4, -, k6, k7, k8⟩ := hK ω t ht
      exact ⟨k1, k2, k3, k4, k6, k7, k8⟩
  have hmt : ∀ ω (t : ℝ≥0), min t (τ ω) ≤ τ ω := fun ω t => min_le_right _ _
  refine
    { hm := hm
      hN := hNn
      hT := T.2
      S_ge := fun t ω => (hB ω _ (hmt ω t)).2.2.2.2.1
      S_prim := hpS
      Lx_prim := hpLx
      Ly_prim := hpLy
      Lz_prim := hpLz
      X_cont := fun ω => (((hcont ω).2.1.comp (hcmin ω)).add
        ((hcont ω).2.2.1.comp (hcmin ω))).div_const 2
      μX_int := fun ω a b => (hpX ω).int a b
      X_eq := fun p p' ω => by
        have h := (hpX ω).eq p p'
        simp only [Real.toNNReal_coe] at h
        simp only [stpX, stpP]
        linarith
      mart := ?_
      stop := hτs
      τ_le := hτT
      S_ad := adapted_stop (Y := fun t ω => pS (x₁ t ω) (x₂ t ω) (y₁ t ω) (y₂ t ω))
        (fun t => ((((a1 t).measurable.add (a2 t).measurable).div_const 2).add
          (((a3 t).measurable.add (a4 t).measurable).div_const 2)).stronglyMeasurable)
        (fun ω => (((hcont ω).2.1.add (hcont ω).2.2.1).div_const 2).add
          (((hcont ω).2.2.2.1.add (hcont ω).2.2.2.2.1).div_const 2)) hτs
      X_ad := adapted_stop (Y := fun t ω => (x₁ t ω + x₂ t ω) / 2)
        (fun t => (((a1 t).measurable.add (a2 t).measurable).div_const 2).stronglyMeasurable)
        (fun ω => ((hcont ω).2.1.add (hcont ω).2.2.1).div_const 2) hτs
      Lx_ad := hL a1 a2 (fun ω => (hcont ω).2.1) (fun ω => (hcont ω).2.2.1)
      Ly_ad := hL a3 a4 (fun ω => (hcont ω).2.2.2.1) (fun ω => (hcont ω).2.2.2.2.1)
      Lz_ad := hL a5 a6 (fun ω => (hcont ω).2.2.2.2.2.1) (fun ω => (hcont ω).2.2.2.2.2.2)
      M_bdd := fun t ω _ => (hB ω _ (hmt ω t)).2.2.2.2.2.1
      X_bdd := fun t ω _ => by
        obtain ⟨b1, b2, -⟩ := hB ω _ (hmt ω t)
        obtain ⟨n1, n2, -⟩ := hnonneg (min t (τ ω)) ω (min_le_right _ _)
        simp only [stpX]
        rw [abs_of_nonneg (by positivity)]
        linarith
      Lx_bdd := fun t ω _ => by
        obtain ⟨b1, b2, -⟩ := hB ω _ (hmt ω t)
        obtain ⟨n1, n2, -⟩ := hnonneg (min t (τ ω)) ω (min_le_right _ _)
        simp only [stpL, abs_abs]
        exact (abs_sub_le_of_nonneg_of_le n1 b1 n2 b2).trans hN
      Ly_bdd := fun t ω _ => by
        obtain ⟨-, -, b3, b4, -⟩ := hB ω _ (hmt ω t)
        obtain ⟨-, -, n3, n4⟩ := hnonneg (min t (τ ω)) ω (min_le_right _ _)
        simp only [stpL, abs_abs]
        exact (abs_sub_le_of_nonneg_of_le n3 b3 n4 b4).trans hN
      Lz_bdd := fun t ω _ => by
        simp only [stpL, abs_abs]
        exact (hB ω _ (hmt ω t)).2.2.2.2.2.2
      var := fun ω => ?_
      cond := fun ω => ?_ }
  · have h := martingale_stop hmart (fun ω => (hcont ω).1) hτs
    have e : (fun t ω => stpP M τ (min t (τ ω)) ω) = fun t ω => M (min t (τ ω)) ω := by
      funext t ω
      simp only [stpP, min_assoc, min_self]
    rw [e]
    exact h
  · -- the variation bound
    have hτ0 : (0 : ℝ) ≤ τ ω := (τ ω).2
    have hint : IntervalIntegrable (fun v =>
        |dσ q μ l r x₁ x₂ y₁ y₂ τ v ω| + |dμ q μ l r x₁ x₂ y₁ y₂ τ v ω| +
        |dℓ (twoDx q μ l r) x₁ x₂ x₁ x₂ y₁ y₂ τ v ω| +
        |dℓ (twoDy q μ l r) y₁ y₂ x₁ x₂ y₁ y₂ τ v ω| +
        |dℓ (twoDW q μ l r) W₁ W₂ x₁ x₂ y₁ y₂ τ v ω|) volume 0 (τ ω) :=
      (((((hpS ω).int 0 _).abs.add ((hpX ω).int 0 _).abs).add ((hpLx ω).int 0 _).abs).add
        ((hpLy ω).int 0 _).abs).add ((hpLz ω).int 0 _).abs
    have hint2 : IntervalIntegrable (fun v => pcA l r * dσ q μ l r x₁ x₂ y₁ y₂ τ v ω +
        pcB q μ l r) volume 0 (τ ω) :=
      (((hpS ω).int 0 _).const_mul _).add intervalIntegrable_const
    have hne : ∀ v : ℝ, ¬ (0 < v ∧ v < τ ω) → ∀ g : ℝ → ℝ, cutAt (τ ω) (posDens g) v = 0 :=
      fun v hv g => by
        unfold cutAt posDens
        split_ifs with h1 h2
        · exact absurd ⟨h2, h1⟩ hv
        · rfl
        · rfl
    have hle : ∫ v in (0 : ℝ)..τ ω, (|dσ q μ l r x₁ x₂ y₁ y₂ τ v ω| +
        |dμ q μ l r x₁ x₂ y₁ y₂ τ v ω| + |dℓ (twoDx q μ l r) x₁ x₂ x₁ x₂ y₁ y₂ τ v ω| +
        |dℓ (twoDy q μ l r) y₁ y₂ x₁ x₂ y₁ y₂ τ v ω| +
        |dℓ (twoDW q μ l r) W₁ W₂ x₁ x₂ y₁ y₂ τ v ω|) ≤
        ∫ v in (0 : ℝ)..τ ω, (pcA l r * dσ q μ l r x₁ x₂ y₁ y₂ τ v ω + pcB q μ l r) := by
      refine intervalIntegral.integral_mono_ae_restrict hτ0 hint hint2 ?_
      filter_upwards [ae_restrict_of_ae (hocc ω)] with v hv
      by_cases h1 : 0 < v ∧ v < τ ω
      · have hlt : v.toNNReal < τ ω := (Real.toNNReal_lt_iff_lt_coe h1.1.le).2 h1.2
        obtain ⟨o1, o2, o3, o4, -⟩ := hO ω _ hlt
        obtain ⟨n1, n2, n3, n4⟩ := hnonneg v.toNNReal ω hlt.le
        obtain ⟨z1, z2, z3, z4⟩ := hv h1.1 hlt
        simp only [dσ, dμ, dℓ, cutAt, posDens, h1.2, h1.1, ↓reduceIte]
        exact gs_le _ _ ⟨lt_of_le_of_ne n1 (Ne.symm z1), o1.le⟩
          ⟨lt_of_le_of_ne n2 (Ne.symm z2), o2.le⟩ ⟨lt_of_le_of_ne n3 (Ne.symm z3), o3.le⟩
          ⟨lt_of_le_of_ne n4 (Ne.symm z4), o4.le⟩
      · simp only [dσ, dμ, dℓ, hne v h1, abs_zero, add_zero, mul_zero, zero_add]
        exact pcB_nonneg q μ l r
    refine hle.trans ?_
    rw [intervalIntegral.integral_add (((hpS ω).int 0 _).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, ← (hpS ω).eq, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
    have hS1 : rp (stpS x₁ x₂ y₁ y₂ τ) ω (τ ω) ≤ 2 * π := by
      obtain ⟨b1, b2, b3, b4, -⟩ := hB ω _ (hmt ω (τ ω))
      simp only [rp, Real.toNNReal_coe, stpS, pS]
      linarith
    have hS0 : 0 ≤ rp (stpS x₁ x₂ y₁ y₂ τ) ω 0 :=
      hm.le.trans (hB ω _ (hmt ω (0 : ℝ).toNNReal)).2.2.2.2.1
    have hcA := pcA_nonneg l r
    have hcB := pcB_nonneg q μ l r
    have e1 : pcA l r * (rp (stpS x₁ x₂ y₁ y₂ τ) ω (τ ω) - rp (stpS x₁ x₂ y₁ y₂ τ) ω 0) ≤
        pcA l r * (2 * π) := mul_le_mul_of_nonneg_left (by linarith) hcA
    have e2 : (τ ω : ℝ) * pcB q μ l r ≤ pcB q μ l r * T := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hτT ω) hcB
    linarith
  · -- the pointwise conditions
    have hne0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
    filter_upwards [hocc ω, hne0] with v hv hv0 hv0' hvτ
    have hpos : 0 < v := lt_of_le_of_ne hv0' (Ne.symm hv0)
    have hlt : v.toNNReal < τ ω := (Real.toNNReal_lt_iff_lt_coe hv0').2 hvτ
    obtain ⟨o1, o2, o3, o4, o5, -⟩ := hO ω _ hlt
    obtain ⟨n1, n2, n3, n4⟩ := hnonneg v.toNNReal ω hlt.le
    obtain ⟨z1, z2, z3, z4⟩ := hv hpos hlt
    have hmn := min_toNNReal_of_lt hvτ
    simp only [rp, stpS, stpX, stpL, dσ, dμ, dℓ, rprod, cutAt, posDens, hvτ,
      hpos, ↓reduceIte, hmn]
    simp only [rp] at z1 z2 z3 z4
    exact pairδ_spec q μ w _ _ _ _ _ _ ⟨lt_of_le_of_ne n1 (Ne.symm z1), o1.le⟩
      ⟨lt_of_le_of_ne n2 (Ne.symm z2), o2.le⟩ ⟨lt_of_le_of_ne n3 (Ne.symm z3), o3.le⟩
      ⟨lt_of_le_of_ne n4 (Ne.symm z4), o4.le⟩ o5.le


namespace PairPaths

omit [IsProbabilityMeasure P]

variable {M x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → Ω → ℝ}
  (hp : PairPaths q μ l r P 𝓕 M x₁ x₂ y₁ y₂ W₁ W₂)
include hp

theorem eqS (ω : Ω) (t : ℝ≥0) :
    pS (x₁ t ω) (x₂ t ω) (y₁ t ω) (y₂ t ω) = pS (x₁ 0 ω) (x₂ 0 ω) (y₁ 0 ω) (y₂ 0 ω) +
      ∫ v in (0 : ℝ)..t, pσ q μ l r (rp x₁ ω v) (rp x₂ ω v) (rp y₁ ω v) (rp y₂ ω v) := by
  obtain ⟨i1, i2, i3, i4, -, -⟩ := hp.int ω t t.2
  simp only [pσ]
  rw [intervalIntegral.integral_add ((i1.add i2).div_const 2) ((i3.add i4).div_const 2),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_add i3 i4,
    hp.x₁_eq t ω, hp.x₂_eq t ω, hp.y₁_eq t ω, hp.y₂_eq t ω]
  unfold pS
  ring

theorem eqX (ω : Ω) (t : ℝ≥0) :
    (x₁ t ω + x₂ t ω) / 2 - M t ω = (x₁ 0 ω + x₂ 0 ω) / 2 - M 0 ω +
      ∫ v in (0 : ℝ)..t, pμ q μ l r (rp x₁ ω v) (rp x₂ ω v) (rp y₁ ω v) (rp y₂ ω v) := by
  obtain ⟨i1, i2, -, -, -, -⟩ := hp.int ω t t.2
  simp only [pμ]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add i1 i2, hp.x₁_eq t ω,
    hp.x₂_eq t ω, hp.M_zero ω]
  ring

theorem eqDx (ω : Ω) (t : ℝ≥0) :
    x₁ t ω - x₂ t ω = (x₁ 0 ω - x₂ 0 ω) + ∫ v in (0 : ℝ)..t,
      (twoDx q μ l r (rp x₁ ω v) (rp y₁ ω v) - twoDx q μ l r (rp x₂ ω v) (rp y₂ ω v)) := by
  obtain ⟨i1, i2, -, -, -, -⟩ := hp.int ω t t.2
  rw [intervalIntegral.integral_sub i1 i2, hp.x₁_eq t ω, hp.x₂_eq t ω]
  ring

theorem eqDy (ω : Ω) (t : ℝ≥0) :
    y₁ t ω - y₂ t ω = (y₁ 0 ω - y₂ 0 ω) + ∫ v in (0 : ℝ)..t,
      (twoDy q μ l r (rp x₁ ω v) (rp y₁ ω v) - twoDy q μ l r (rp x₂ ω v) (rp y₂ ω v)) := by
  obtain ⟨-, -, i1, i2, -, -⟩ := hp.int ω t t.2
  rw [intervalIntegral.integral_sub i1 i2, hp.y₁_eq t ω, hp.y₂_eq t ω]
  ring

theorem eqDW (ω : Ω) (t : ℝ≥0) :
    W₁ t ω - W₂ t ω = (W₁ 0 ω - W₂ 0 ω) + ∫ v in (0 : ℝ)..t,
      (twoDW q μ l r (rp x₁ ω v) (rp y₁ ω v) - twoDW q μ l r (rp x₂ ω v) (rp y₂ ω v)) := by
  obtain ⟨-, -, -, -, i1, i2⟩ := hp.int ω t t.2
  rw [intervalIntegral.integral_sub i1 i2, hp.W₁_eq t ω, hp.W₂_eq t ω]
  ring

theorem cont_stU (ω : Ω) : Continuous fun t => pairSt M x₁ x₂ y₁ y₂ W₁ W₂ t ω := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hp.cont ω
  exact h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h0.prodMk (h5.sub h6)))))

theorem adapted_stU : Adapted 𝓕 (pairSt M x₁ x₂ y₁ y₂ W₁ W₂) := fun t => by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hp.ad
  exact (a1 t).measurable.prodMk ((a2 t).measurable.prodMk ((a3 t).measurable.prodMk
    ((a4 t).measurable.prodMk ((hp.mart.1 t).measurable.prodMk
      ((a5 t).measurable.sub (a6 t).measurable)))))

variable {δ' m N : ℝ} {T : ℝ≥0} {ξ : Ω → ℝ≥0}

theorem isStoppingTime_pairExit (hξ : IsStoppingTime 𝓕 fun ω => (ξ ω : WithTop ℝ≥0)) :
    IsStoppingTime 𝓕 fun ω => (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ δ' m N T ξ ω : WithTop ℝ≥0) := by
  have h1 := isStoppingTime_exit hp.adapted_stU hp.cont_stU (isOpen_regO δ' m N).isClosed_compl T
  have e : (fun ω => (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ δ' m N T ξ ω : WithTop ℝ≥0)) =
      fun ω => min ((hittingBtwn (pairSt M x₁ x₂ y₁ y₂ W₁ W₂) (regO δ' m N)ᶜ 0 T ω : ℝ≥0) :
        WithTop ℝ≥0) (ξ ω : WithTop ℝ≥0) := funext fun ω => WithTop.coe_min _ _
  rw [e]
  exact h1.min hξ

theorem mem_regO (ω : Ω) {t : ℝ≥0} (ht : t < pairExit M x₁ x₂ y₁ y₂ W₁ W₂ δ' m N T ξ ω) :
    pairSt M x₁ x₂ y₁ y₂ W₁ W₂ t ω ∈ regO δ' m N := by
  have h := notMem_of_lt_hittingBtwn (lt_of_lt_of_le ht (min_le_left _ _)) (zero_le : (0 : ℝ≥0) ≤ t)
  simpa using h

theorem mem_regK (h0 : ∀ ω, pairSt M x₁ x₂ y₁ y₂ W₁ W₂ 0 ω ∈ regO δ' m N) (ω : Ω) {t : ℝ≥0}
    (ht : t ≤ pairExit M x₁ x₂ y₁ y₂ W₁ W₂ δ' m N T ξ ω) :
    pairSt M x₁ x₂ y₁ y₂ W₁ W₂ t ω ∈ regK δ' m N := by
  set τ := pairExit M x₁ x₂ y₁ y₂ W₁ W₂ δ' m N T ξ ω with hτ
  rcases ht.lt_or_eq with h | h
  · exact regO_subset_regK _ _ _ (hp.mem_regO ω h)
  subst h
  by_cases hτ0 : τ = 0
  · rw [hτ0]; exact regO_subset_regK _ _ _ (h0 ω)
  have hZ : IsClosed {s | pairSt M x₁ x₂ y₁ y₂ W₁ W₂ s ω ∈ regK δ' m N} :=
    (isClosed_regK δ' m N).preimage (hp.cont_stU ω)
  have hsub : Iio τ ⊆ {s | pairSt M x₁ x₂ y₁ y₂ W₁ W₂ s ω ∈ regK δ' m N} := fun s hs =>
    regO_subset_regK _ _ _ (hp.mem_regO ω hs)
  have hcl : τ ∈ closure (Iio τ) := by
    rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 hτ0⟩]; exact mem_Iic.2 le_rfl
  exact hZ.closure_subset_iff.2 hsub hcl

/-- **The comparison data of two pair solutions** (answer 021-strong, sections 1–2): stopped at
the comparison exit, the mean width, the mean gap, the martingale and the absolute differences
form `PairData` with the constant `K₀ q μ l r`, the weights `w : Wts r l`, the lower width `m`,
the bound `N ≥ π` and the variation bound `pcA · 2π + pcB · T`. -/
theorem toPairData [IsProbabilityMeasure P] (w : Wts r l) {m N : ℝ} {T : ℝ≥0} {ξ : Ω → ℝ≥0}
    (hξ : IsStoppingTime 𝓕 fun ω => (ξ ω : WithTop ℝ≥0)) (hm : 0 < m) (hN : π ≤ N)
    (h0 : ∀ ω, pairSt M x₁ x₂ y₁ y₂ W₁ W₂ 0 ω ∈ regO (pairδ q μ w) m N) :
    w.PairData (K₀ q μ l r) P 𝓕 (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ)
      (stpS x₁ x₂ y₁ y₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
      (stpX x₁ x₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
      (stpP M (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
      (stpL x₁ x₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
      (stpL y₁ y₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
      (stpL W₁ W₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
      (dσ q μ l r x₁ x₂ y₁ y₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
      (dμ q μ l r x₁ x₂ y₁ y₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
      (dℓ (twoDx q μ l r) x₁ x₂ x₁ x₂ y₁ y₂
        (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
      (dℓ (twoDy q μ l r) y₁ y₂ x₁ x₂ y₁ y₂
        (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
      (dℓ (twoDW q μ l r) W₁ W₂ x₁ x₂ y₁ y₂
        (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
      (rprod x₁ x₂) (rprod y₁ y₂) m N (pcA l r * (2 * π) + pcB q μ l r * T) T := by
  set τ := pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ with hτd
  have hτs : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0) := hp.isStoppingTime_pairExit hξ
  have hK : ∀ ω (t : ℝ≥0), t ≤ τ ω → pairSt M x₁ x₂ y₁ y₂ W₁ W₂ t ω ∈ regK (pairδ q μ w) m N :=
    fun ω t ht => hp.mem_regK h0 ω ht
  have hτT : ∀ ω, (τ ω : ℝ) ≤ T := fun ω =>
    NNReal.coe_le_coe.2 ((min_le_left _ _).trans (hittingBtwn_le ω))
  -- the paths with densities from time `0`
  have hi : ∀ ω (t : ℝ), 0 ≤ t → _ := hp.int
  have hiσ : ∀ ω (t : ℝ), 0 ≤ t → IntervalIntegrable
      (fun v => pσ q μ l r (rp x₁ ω v) (rp x₂ ω v) (rp y₁ ω v) (rp y₂ ω v)) volume 0 t :=
    fun ω t ht => by
      obtain ⟨i1, i2, i3, i4, -, -⟩ := hi ω t ht
      exact ((i1.add i2).div_const 2).add ((i3.add i4).div_const 2)
  have hiμ : ∀ ω (t : ℝ), 0 ≤ t → IntervalIntegrable
      (fun v => pμ q μ l r (rp x₁ ω v) (rp x₂ ω v) (rp y₁ ω v) (rp y₂ ω v)) volume 0 t :=
    fun ω t ht => by
      obtain ⟨i1, i2, -, -, -, -⟩ := hi ω t ht
      exact (i1.add i2).div_const 2
  have hpS : ∀ ω, IsPrim (rp (stpS x₁ x₂ y₁ y₂ τ) ω) fun v => dσ q μ l r x₁ x₂ y₁ y₂ τ v ω :=
    fun ω => isPrim_stopPath (hiσ ω) (hp.eqS ω) (τ ω)
  have hpX : ∀ ω, IsPrim (fun v : ℝ => (x₁ (min v.toNNReal (τ ω)) ω +
      x₂ (min v.toNNReal (τ ω)) ω) / 2 - M (min v.toNNReal (τ ω)) ω)
      fun v => dμ q μ l r x₁ x₂ y₁ y₂ τ v ω :=
    fun ω => isPrim_stopPath (F := fun t => (x₁ t ω + x₂ t ω) / 2 - M t ω) (hiμ ω) (hp.eqX ω)
      (τ ω)
  have hpLx : ∀ ω, IsPrim (rp (stpL x₁ x₂ τ) ω)
      fun v => dℓ (twoDx q μ l r) x₁ x₂ x₁ x₂ y₁ y₂ τ v ω := fun ω =>
    isPrim_absStop (F := fun t => x₁ t ω - x₂ t ω)
      (fun t ht => by obtain ⟨i1, i2, -, -, -, -⟩ := hi ω t ht; exact i1.sub i2) (hp.eqDx ω) (τ ω)
  have hpLy : ∀ ω, IsPrim (rp (stpL y₁ y₂ τ) ω)
      fun v => dℓ (twoDy q μ l r) y₁ y₂ x₁ x₂ y₁ y₂ τ v ω := fun ω =>
    isPrim_absStop (F := fun t => y₁ t ω - y₂ t ω)
      (fun t ht => by obtain ⟨-, -, i1, i2, -, -⟩ := hi ω t ht; exact i1.sub i2) (hp.eqDy ω) (τ ω)
  have hpLz : ∀ ω, IsPrim (rp (stpL W₁ W₂ τ) ω)
      fun v => dℓ (twoDW q μ l r) W₁ W₂ x₁ x₂ y₁ y₂ τ v ω := fun ω =>
    isPrim_absStop (F := fun t => W₁ t ω - W₂ t ω)
      (fun t ht => by obtain ⟨-, -, -, -, i1, i2⟩ := hi ω t ht; exact i1.sub i2) (hp.eqDW ω) (τ ω)
  exact pairData_of_stopped_primitives w hm hN hτs hτT hK (fun ω t ht => hp.mem_regO ω ht)
    hp.mart hp.ad hp.cont (fun t ω _ => hp.nonneg t ω)
    (fun ω => (hp.occ ω).mono fun _ hv hv0 _ => hv hv0)
    hpS hpX hpLx hpLy hpLz

end PairPaths

end Pair

/-! ### The stopped expectation inequality -/

section Expect

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- The comparison functional `D` along processes stopped at `τ`. -/
def stD {a b : ℝ} (w : Wts a b) (S X Lx Ly Lz : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  w.D (S (min t (τ ω)) ω) (X (min t (τ ω)) ω / S (min t (τ ω)) ω) (Lx (min t (τ ω)) ω)
    (Ly (min t (τ ω)) ω) (Lz (min t (τ ω)) ω)

/-- **The stopped expectation inequality** (answer 021-strong, section 2): for comparison data
with the mean ratio in `[0, 1]` and nonnegative differences,
`E[D(t ∧ τ) | 𝓕₀] ≤ e^{K t} D(0)` for one constant `K ≥ 0`. -/
theorem condExp_stD_le {a b : ℝ} {w : Wts a b} {K₀ : ℝ} {τ : Ω → ℝ≥0}
    {S X M Lx Ly Lz : ℝ≥0 → Ω → ℝ} {σ μX ℓx ℓy ℓz h k : ℝ → Ω → ℝ} {m N V T : ℝ}
    (hp : w.PairData K₀ P 𝓕 τ S X M Lx Ly Lz σ μX ℓx ℓy ℓz h k m N V T)
    (ha : -2 < a) (hb : -2 < b) (hK₀ : 0 ≤ K₀)
    (hu : ∀ t ω, X (min t (τ ω)) ω / S (min t (τ ω)) ω ∈ Icc (0 : ℝ) 1)
    (hL : ∀ t ω, 0 ≤ Lx (min t (τ ω)) ω ∧ 0 ≤ Ly (min t (τ ω)) ω ∧ 0 ≤ Lz (min t (τ ω)) ω) :
    ∃ K, 0 ≤ K ∧ ∀ t : ℝ≥0, P[stD w S X Lx Ly Lz τ t | 𝓕 0] ≤ᵐ[P]
      fun ω => Real.exp (K * t) * stD w S X Lx Ly Lz τ 0 ω := by
  obtain ⟨K, hK0, hK⟩ := w.exists_genBound ha hb hK₀
  refine ⟨K, hK0, fun t => ?_⟩
  set F : ℝ≥0 → Ω → ℝ := fun t ω =>
    Real.exp (-K * ((min t (τ ω) : ℝ≥0) : ℝ)) * stD w S X Lx Ly Lz τ t ω with hFd
  have hsm : Supermartingale F 𝓕 P := hp.supermartingale hK0 hK
  have hmw := w.mw_pos ha hb
  have hD : ∀ t ω, 0 ≤ stD w S X Lx Ly Lz τ t ω := fun t ω => by
    obtain ⟨l1, l2, l3⟩ := hL t ω
    have hS : 0 ≤ S (min t (τ ω)) ω := hp.hm.le.trans (hp.S_ge _ ω)
    have hf := w.mw_le_f (hu t ω)
    have hg := w.mw_le_g (hu t ω)
    have hη := w.hη
    unfold stD Wts.D Wts.Lw
    refine mul_nonneg (Real.rpow_nonneg hS _) ?_
    have := mul_nonneg (hmw.le.trans hf) l1
    have := mul_nonneg (hmw.le.trans hg) l2
    have := mul_nonneg hη.le l3
    linarith
  have h0 : ∀ ω, F 0 ω = stD w S X Lx Ly Lz τ 0 ω := fun ω => by
    simp only [hFd, min_eq_left (zero_le : (0 : ℝ≥0) ≤ τ ω), NNReal.coe_zero, mul_zero,
      Real.exp_zero, one_mul]
  have hle : ∀ ω, stD w S X Lx Ly Lz τ t ω ≤ Real.exp (K * t) * F t ω := fun ω => by
    have hmin : ((min t (τ ω) : ℝ≥0) : ℝ) ≤ t := NNReal.coe_le_coe.2 (min_le_left _ _)
    have e1 : 1 ≤ Real.exp (K * t) * Real.exp (-K * ((min t (τ ω) : ℝ≥0) : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    simp only [hFd, ← mul_assoc]
    exact le_mul_of_one_le_left (hD t ω) e1
  by_cases hi : Integrable (stD w S X Lx Ly Lz τ t) P
  · have h1 : P[stD w S X Lx Ly Lz τ t | 𝓕 0] ≤ᵐ[P]
        P[fun ω => Real.exp (K * t) * F t ω | 𝓕 0] :=
      condExp_mono hi ((hsm.2.2 t).const_mul _) (ae_of_all _ hle)
    have h2 := condExp_smul (μ := P) (Real.exp (K * t)) (F t) (𝓕 0)
    simp only [Pi.smul_def, smul_eq_mul] at h2
    have h3 := hsm.2.1 0 t (zero_le : (0 : ℝ≥0) ≤ t)
    filter_upwards [h1, h2, h3] with ω e1 e2 e3
    rw [e2] at e1
    rw [← h0]
    exact e1.trans (mul_le_mul_of_nonneg_left e3 (Real.exp_pos _).le)
  · rw [condExp_of_not_integrable hi]
    exact ae_of_all _ fun ω => mul_nonneg (Real.exp_pos _).le (hD 0 ω)

/-- **The stopped expectation inequality for two pair solutions**: with `τ` the comparison exit,
`E[D(t ∧ τ) | 𝓕₀] ≤ e^{K t} D(0)` for the mean width, the mean gap and the absolute
differences of the gaps and the drivers. -/
theorem PairPaths.condExp_D_le {q μ l r : ℝ} {M x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hp : PairPaths q μ l r P 𝓕 M x₁ x₂ y₁ y₂ W₁ W₂) (w : Wts r l) (hl : -2 < l) (hr : -2 < r)
    {m N : ℝ} {T : ℝ≥0} {ξ : Ω → ℝ≥0} (hξ : IsStoppingTime 𝓕 fun ω => (ξ ω : WithTop ℝ≥0))
    (hm : 0 < m) (hN : π ≤ N)
    (h0 : ∀ ω, pairSt M x₁ x₂ y₁ y₂ W₁ W₂ 0 ω ∈ regO (pairδ q μ w) m N) :
    ∃ K, 0 ≤ K ∧ ∀ t : ℝ≥0,
      P[stD w (stpS x₁ x₂ y₁ y₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
        (stpX x₁ x₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
        (stpL x₁ x₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
        (stpL y₁ y₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
        (stpL W₁ W₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
        (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ) t | 𝓕 0] ≤ᵐ[P]
      fun ω => Real.exp (K * t) *
        stD w (stpS x₁ x₂ y₁ y₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
          (stpX x₁ x₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
          (stpL x₁ x₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
          (stpL y₁ y₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
          (stpL W₁ W₂ (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ))
          (pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ) 0 ω := by
  refine condExp_stD_le (hp.toPairData w hξ hm hN h0) hr hl (K₀_nonneg q μ l r)
    (fun t ω => ?_) (fun t ω => ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _⟩)
  set τ := pairExit M x₁ x₂ y₁ y₂ W₁ W₂ (pairδ q μ w) m N T ξ
  have hs : min (min t (τ ω)) (τ ω) ≤ τ ω := min_le_right _ _
  obtain ⟨-, -, -, -, -, k6, -⟩ := hp.mem_regK h0 ω hs
  obtain ⟨n1, n2, n3, n4⟩ := hp.nonneg (min (min t (τ ω)) (τ ω)) ω
  have hS : 0 < pS (x₁ (min (min t (τ ω)) (τ ω)) ω) (x₂ (min (min t (τ ω)) (τ ω)) ω)
      (y₁ (min (min t (τ ω)) (τ ω)) ω) (y₂ (min (min t (τ ω)) (τ ω)) ω) := hm.trans_le k6
  simp only [stpX, stpS] at hS ⊢
  refine ⟨div_nonneg (by positivity) hS.le, (div_le_one hS).2 ?_⟩
  unfold pS
  linarith

end Expect

end IGBlueprint.Lib.N21_1Pair
