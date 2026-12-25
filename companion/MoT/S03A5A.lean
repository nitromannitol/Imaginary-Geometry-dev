import Mathlib
import QuantumZipper.Proofs.Probability.CameronMartin

/-!
# A5, part A: moments of order below one, for a log-correlated Gaussian process (abstract)

`LF P Y K s₀ b C`: a centered Gaussian process `Y (s, t)`, `t ∈ X`, `s` = logarithm of the inverse scale, with
`Cov = b · min (s, s', log 1/|t-u|) + O(C)`. The small moments follow from Hölder's inequality with the weight `exp (-(1-q) Y(ρ, t₀))`, the value
at the coarse scale of the whole ball. This gives the exponent of Kahane's comparison, without interpolation.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A5

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- `exp` with values in `[0, ∞]`. -/
def ex (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

theorem ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex; rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem ex_rpow (x p : ℝ) : ex x ^ p = ex (x * p) := by
  unfold ex; rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), Real.exp_mul]

theorem ex_mono {x y : ℝ} (h : x ≤ y) : ex x ≤ ex y := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
theorem ex_ne_top (x : ℝ) : ex x ≠ ⊤ := ENNReal.ofReal_ne_top
theorem ex_ne_zero (x : ℝ) : ex x ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos x)).ne'
theorem ex_zero : ex 0 = 1 := by simp [ex]
theorem measurable_ex : Measurable ex := Real.measurable_exp.ennreal_ofReal

/-- Hölder: a moment of order `p < 1` from a tilted mean. -/
theorem holder_small {F : Ω → ℝ≥0∞} (hF : AEMeasurable F P) {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    (a : ℝ) : ∫⁻ ω, F ω ^ p ∂P ≤ (∫⁻ ω, F ω * ex (-a * Z ω) ∂P) ^ p * (∫⁻ ω, ex (a * p / (1 - p) * Z ω) ∂P) ^ (1 - p) := by
  have h2 : 0 < 1 - p := by linarith
  have := ENNReal.lintegral_mul_norm_pow_le (μ := P) (f := fun ω => F ω * ex (-a * Z ω)) (g := fun ω => ex (a * p / (1 - p) * Z ω))
    (hF.mul (measurable_ex.comp_aemeasurable (hZ.const_mul _))) (measurable_ex.comp_aemeasurable (hZ.const_mul _)) h0.le h2.le (by ring)
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) this
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ex_rpow, ex_rpow, mul_assoc, ← ex_add,
    show -a * Z ω * p + a * p / (1 - p) * Z ω * (1 - p) = 0 by field_simp; ring, ex_zero, mul_one]

section Gauss
variable {I : Type} {Y : I → Ω → ℝ}

/-- The exponential moment of a combination of three values. -/
theorem exp_three (hY : IsGaussianProcess Y P) (h0 : ∀ i, P[Y i] = 0) (i j k : I) (a b c : ℝ) :
    ∫⁻ ω, ex (a * Y i ω + b * Y j ω + c * Y k ω) ∂P =
      ex ((a ^ 2 * covK Y P i i + b ^ 2 * covK Y P j j + c ^ 2 * covK Y P k k + 2 * a * b * covK Y P i j +
        2 * a * c * covK Y P i k + 2 * b * c * covK Y P j k) / 2) := by
  have hX : IsGaussianProcess (fun (l : Fin 3) => Y (![i, j, k] l)) P := hY.comp_right ![i, j, k]
  have hG := hasGaussianLaw_finsetComb hX Finset.univ ![a, b, c]
  have hm := integral_finsetComb hX (fun l => h0 _) Finset.univ ![a, b, c]
  obtain ⟨hi, he⟩ := gauss_exp hX (fun l => h0 _) hG hm
  have hv : Var[fun ω => ∑ l : Fin 3, ![a, b, c] l * Y (![i, j, k] l) ω; P] =
      a ^ 2 * covK Y P i i + b ^ 2 * covK Y P j j + c ^ 2 * covK Y P k k + 2 * a * b * covK Y P i j +
        2 * a * c * covK Y P i k + 2 * b * c * covK Y P j k := by
    rw [← covariance_self hG.aemeasurable, covariance_finsetComb hX]
    have s1 : covK Y P j i = covK Y P i j := covariance_comm _ _
    have s2 : covK Y P k i = covK Y P i k := covariance_comm _ _
    have s3 : covK Y P k j = covK Y P j k := covariance_comm _ _
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change a * (a * covK Y P i i + b * covK Y P i j + c * covK Y P i k) + b * (a * covK Y P j i + b * covK Y P j j + c * covK Y P j k) +
      c * (a * covK Y P k i + b * covK Y P k j + c * covK Y P k k) = _
    rw [s1, s2, s3]; ring
  have hs : ∀ ω, ∑ l : Fin 3, ![a, b, c] l * Y (![i, j, k] l) ω = a * Y i ω + b * Y j ω + c * Y k ω := fun ω => by
    simp [Fin.sum_univ_three]
  rw [hv] at he
  simp only [hs] at he hi
  unfold ex
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => (Real.exp_pos _).le)]

/-- The Wick exponential. -/
def wk (Y : I → Ω → ℝ) (P : Measure Ω) (i : I) (ω : Ω) : ℝ≥0∞ := ex (Y i ω - covK Y P i i / 2)

theorem lintegral_wk (hY : IsGaussianProcess Y P) (h0 : ∀ i, P[Y i] = 0) (i : I) : ∫⁻ ω, wk Y P i ω ∂P = 1 := by
  have h := exp_three hY h0 i i i 1 0 0
  have e : ∀ ω, wk Y P i ω = ex (1 * Y i ω + 0 * Y i ω + 0 * Y i ω) * ex (-(covK Y P i i / 2)) := fun ω => by
    rw [← ex_add]; unfold wk; congr 1; ring
  simp only [e]
  rw [lintegral_mul_const' _ _ (ex_ne_top _), h, ← ex_add, ← ex_zero]; congr 1; ring

theorem lintegral_wk_tilt (hY : IsGaussianProcess Y P) (h0 : ∀ i, P[Y i] = 0) (i k : I) (c : ℝ) :
    ∫⁻ ω, wk Y P i ω * ex (c * Y k ω) ∂P = ex (c ^ 2 * covK Y P k k / 2 + c * covK Y P i k) := by
  have h := exp_three hY h0 i i k 1 0 c
  have e : ∀ ω, wk Y P i ω * ex (c * Y k ω) = ex (1 * Y i ω + 0 * Y i ω + c * Y k ω) * ex (-(covK Y P i i / 2)) := fun ω => by
    unfold wk; rw [← ex_add, ← ex_add]; congr 1; ring
  simp only [e]
  rw [lintegral_mul_const' _ _ (ex_ne_top _), h, ← ex_add]; congr 1; ring

theorem lintegral_wk_wk_tilt (hY : IsGaussianProcess Y P) (h0 : ∀ i, P[Y i] = 0) (i j k : I) (c : ℝ) :
    ∫⁻ ω, wk Y P i ω * (wk Y P j ω * ex (c * Y k ω)) ∂P =
      ex (covK Y P i j + c ^ 2 * covK Y P k k / 2 + c * covK Y P i k + c * covK Y P j k) := by
  have h := exp_three hY h0 i j k 1 1 c
  have e : ∀ ω, wk Y P i ω * (wk Y P j ω * ex (c * Y k ω)) =
      ex (1 * Y i ω + 1 * Y j ω + c * Y k ω) * ex (-(covK Y P i i / 2) - covK Y P j j / 2) := fun ω => by
    unfold wk; rw [← ex_add, ← ex_add, ← ex_add]; congr 1; ring
  simp only [e]
  rw [lintegral_mul_const' _ _ (ex_ne_top _), h, ← ex_add]; congr 1; ring

theorem lintegral_exp_one (hY : IsGaussianProcess Y P) (h0 : ∀ i, P[Y i] = 0) (k : I) (c : ℝ) :
    ∫⁻ ω, ex (c * Y k ω) ∂P = ex (c ^ 2 * covK Y P k k / 2) := by
  have h := exp_three hY h0 k k k c 0 0
  simp only [zero_mul, add_zero] at h
  rw [h]; congr 1; ring

end Gauss

variable {X : Type} [MetricSpace X] [MeasurableSpace X]

/-- **A log-correlated Gaussian process**: `Cov (Y (s,t), Y (s',u)) = b · min (s, s', log 1/|t-u|) + O(C)` for `s, s' ≥ s₀`, `t, u ∈ K`. -/
structure LF (P : Measure Ω) (Y : ℝ × X → Ω → ℝ) (K : Set X) (s₀ b C : ℝ) : Prop where
  gauss : IsGaussianProcess Y P
  cent : ∀ i, P[Y i] = 0
  meas : Measurable fun p : Ω × (ℝ × X) => Y p.2 p.1
  b0 : 0 ≤ b
  up : ∀ ρ s s' : ℝ, ∀ t ∈ K, ∀ u ∈ K, s₀ ≤ s → s₀ ≤ s' → (s ≤ ρ ∨ Real.exp (-ρ) / 2 ≤ dist t u) → covK Y P (s, t) (s', u) ≤ b * ρ + C
  lo : ∀ ρ s s' : ℝ, ∀ t ∈ K, ∀ u ∈ K, s₀ ≤ ρ → ρ ≤ s → ρ ≤ s' → dist t u ≤ Real.exp (-ρ) → b * ρ - C ≤ covK Y P (s, t) (s', u)

variable {Y : ℝ × X → Ω → ℝ} {K : Set X} {s₀ b C : ℝ}

theorem covK_comm {I : Type} {Y : I → Ω → ℝ} (i j : I) : covK Y P i j = covK Y P j i := covariance_comm _ _

namespace LF
variable (H : LF P Y K s₀ b C)
include H

theorem prob : IsProbabilityMeasure P := H.gauss.isProbabilityMeasure
theorem mt (i : ℝ × X) : Measurable (Y i) := H.meas.comp measurable_prodMk_right

theorem meas_cov : Measurable fun i : ℝ × X => covK Y P i i := by
  have := H.prob
  have h1 : Measurable fun p : (ℝ × X) × Ω => Y p.1 p.2 ^ 2 := (H.meas.comp measurable_swap).pow_const 2
  have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  convert h2 using 2 with i
  unfold covK
  rw [covariance_eq_sub ((H.gauss.hasGaussianLaw_eval i).memLp_two) ((H.gauss.hasGaussianLaw_eval i).memLp_two), H.cent, zero_mul,
    sub_zero]
  exact integral_congr_ae (ae_of_all _ fun ω => by simp [sq])

theorem meas_wk : Measurable fun p : Ω × (ℝ × X) => wk Y P p.2 p.1 :=
  measurable_ex.comp (H.meas.sub ((H.meas_cov.comp measurable_snd).div_const 2))

/-- **Moments of order `q < 1`** of a measure on scales `s ≥ ρ` and points of a ball of radius `e^{-ρ}`. -/
theorem small {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {ρ : ℝ} (hρ : s₀ ≤ ρ) {t₀ : X} (ht₀ : t₀ ∈ K) {m : Measure (ℝ × X)} [SFinite m]
    (hm : ∀ᵐ i ∂m, ρ ≤ i.1 ∧ i.2 ∈ K ∧ dist i.2 t₀ ≤ Real.exp (-ρ)) :
    ∫⁻ ω, (∫⁻ i, wk Y P i ω ∂m) ^ q ∂P ≤ m univ ^ q * ex (-(b * ρ * (q * (1 - q) / 2)) + 3 / 2 * |C|) := by
  have hP := H.prob
  have hq : 0 < 1 - q := by linarith
  set Z := Y (ρ, t₀) with hZ
  have hZm : Measurable Z := H.mt _
  have hF : Measurable fun ω => ∫⁻ i, wk Y P i ω ∂m := H.meas_wk.lintegral_prod_right'
  have hv : covK Y P (ρ, t₀) (ρ, t₀) ≤ b * ρ + C := H.up ρ ρ ρ t₀ ht₀ t₀ ht₀ hρ hρ (Or.inl le_rfl)
  refine (holder_small hF.aemeasurable hZm.aemeasurable h0 h1 (1 - q)).trans ?_
  have e1 : ∫⁻ ω, (∫⁻ i, wk Y P i ω ∂m) * ex (-(1 - q) * Z ω) ∂P ≤
      m univ * ex (-(1 - q) * (b * ρ - C) + (1 - q) ^ 2 * (b * ρ + C) / 2) := by
    have : ∀ ω, (∫⁻ i, wk Y P i ω ∂m) * ex (-(1 - q) * Z ω) = ∫⁻ i, wk Y P i ω * ex (-(1 - q) * Z ω) ∂m := fun ω =>
      (lintegral_mul_const' _ _ (ex_ne_top _)).symm
    simp only [this]
    rw [lintegral_lintegral_swap (H.meas_wk.mul (measurable_ex.comp ((hZm.comp measurable_fst).const_mul _))).aemeasurable]
    calc _ ≤ ∫⁻ _, ex (-(1 - q) * (b * ρ - C) + (1 - q) ^ 2 * (b * ρ + C) / 2) ∂m := by
          refine lintegral_mono_ae ?_
          filter_upwards [hm] with i ⟨hi1, hi2, hi3⟩
          rw [lintegral_wk_tilt H.gauss H.cent i (ρ, t₀)]
          refine ex_mono ?_
          have := H.lo ρ i.1 ρ i.2 hi2 t₀ ht₀ hρ hi1 le_rfl hi3
          nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (1 - q)), mul_le_mul_of_nonneg_left this hq.le]
      _ = _ := by rw [lintegral_const, mul_comm]
  have e2 : ∫⁻ ω, ex ((1 - q) * q / (1 - q) * Z ω) ∂P ≤ ex (q ^ 2 * (b * ρ + C) / 2) := by
    rw [mul_div_cancel_left₀ _ hq.ne', lintegral_exp_one H.gauss H.cent (ρ, t₀)]
    exact ex_mono (by nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg q)])
  refine (mul_le_mul' (ENNReal.rpow_le_rpow e1 h0.le) (ENNReal.rpow_le_rpow e2 hq.le)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ex_rpow, ex_rpow, mul_assoc, ← ex_add]
  refine mul_le_mul' le_rfl (ex_mono ?_)
  have e3 : (-(1 - q) * (b * ρ - C) + (1 - q) ^ 2 * (b * ρ + C) / 2) * q + q ^ 2 * (b * ρ + C) / 2 * (1 - q) =
      -(b * ρ * (q * (1 - q) / 2)) + 3 / 2 * (q * (1 - q)) * C := by ring
  rw [e3]
  have h3 : 0 ≤ q * (1 - q) := by positivity
  have h4 : q * (1 - q) ≤ 1 := by nlinarith
  nlinarith [abs_nonneg C, le_abs_self C, mul_le_mul_of_nonneg_left (le_abs_self C) h3, mul_le_mul_of_nonneg_right h4 (abs_nonneg C)]

theorem mean (m : Measure (ℝ × X)) [SFinite m] : ∫⁻ ω, ∫⁻ i, wk Y P i ω ∂m ∂P = m univ := by
  have hP := H.prob
  rw [lintegral_lintegral_swap H.meas_wk.aemeasurable]
  simp only [lintegral_wk H.gauss H.cent, lintegral_one]

end LF

end MoT.S03A5
