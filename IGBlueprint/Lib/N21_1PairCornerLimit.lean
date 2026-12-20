import IGBlueprint.Lib.N21_1PairTelescope
import IGBlueprint.Lib.N21_1PairWidth

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- The singular inverse-width cost is integrable at the entrance because
its exponent is strictly less than one. This bound uses the larger
endpoint width and remains valid when the smaller width is arbitrarily
small. -/
theorem corner_mesh_cost_bound {s₀ s₁ α d C : ℝ} (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (hα : 0 < α) (hα₁ : α < 1) (hd : d ≤ C*(s₀+s₁)) (hC : 0 ≤ C) :
    d*((max s₀ s₁ / 2)^(-α)*(2/(1-α))) ≤
      (2*C*2^α*(2/(1-α)))*(max s₀ s₁)^(1-α) := by
  let s := max s₀ s₁
  have hs : 0 < s := hs₀.trans_le (le_max_left _ _)
  have hsum : s₀+s₁ ≤ 2*s := by
    dsimp [s]
    linarith [le_max_left s₀ s₁,le_max_right s₀ s₁]
  have hd' : d ≤ 2*C*s := hd.trans (by nlinarith [mul_le_mul_of_nonneg_left hsum hC])
  have hmul : 0 ≤ (s/2)^(-α)*(2/(1-α)) := by positivity
  change d*((s/2)^(-α)*(2/(1-α))) ≤ _
  refine (mul_le_mul_of_nonneg_right hd' hmul).trans_eq ?_
  rw [Real.div_rpow hs.le (by norm_num : (0:ℝ) ≤ 2)]
  have hp : (2:ℝ)^(-α) = ((2:ℝ)^α)⁻¹ := Real.rpow_neg (by norm_num) α
  rw [hp,div_inv_eq_mul]
  have hs' : s*s^(-α) = s^(1-α) := by
    calc
      _ = s^(1:ℝ)*s^(-α) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs,sub_eq_add_neg]
  calc
    _ = (2*C*2^α*(2/(1-α)))*(s*s^(-α)) := by ring
    _ = _ := by rw [hs']

/-- On a small radial window, two solutions from the same driver and gap
corner have difference of their three state coordinates bounded by a
constant times the sum of their widths. Both cotangent primitives are
nonnegative and their sum is the width, so no bound on the individual
singular drift is needed. -/
theorem corner_distance_bound {q μ l r : ℝ} {t : ℝ≥0}
    {x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → ℝ} {B : ℝ}
    (hx₁ : 0 ≤ x₁ t) (hx₂ : 0 ≤ x₂ t) (hy₁ : 0 ≤ y₁ t) (hy₂ : 0 ≤ y₂ t)
    {Ix₁ Ix₂ Iy₁ Iy₂ : ℝ}
    (hi1 : 0 ≤ Ix₁) (hi2 : 0 ≤ Ix₂) (hi3 : 0 ≤ Iy₁) (hi4 : 0 ≤ Iy₂)
    (hS₁ : x₁ t+y₁ t = Ix₁+Iy₁) (hS₂ : x₂ t+y₂ t = Ix₂+Iy₂)
    (hW₁ : W₁ t = W₁ 0+B+q*μ*t+r/2*Ix₁-l/2*Iy₁)
    (hW₂ : W₂ t = W₂ 0+B+q*μ*t+r/2*Ix₂-l/2*Iy₂) (hW0 : W₁ 0 = W₂ 0) :
    |x₁ t-x₂ t|+|y₁ t-y₂ t|+|W₁ t-W₂ t| ≤
      (1+|r/2|+|l/2|)*((x₁ t+y₁ t)+(x₂ t+y₂ t)) := by
  have hdx := (abs_sub (x₁ t) (x₂ t)).trans_eq (by rw [abs_of_nonneg hx₁,abs_of_nonneg hx₂])
  have hdy := (abs_sub (y₁ t) (y₂ t)).trans_eq (by rw [abs_of_nonneg hy₁,abs_of_nonneg hy₂])
  have hdW : |W₁ t-W₂ t| ≤ |r/2| *(Ix₁+Ix₂)+|l/2| *(Iy₁+Iy₂) := by
    rw [hW₁,hW₂,hW0,show W₂ 0+B+q*μ*t+r/2*Ix₁-l/2*Iy₁-(W₂ 0+B+q*μ*t+r/2*Ix₂-l/2*Iy₂) =
      r/2*(Ix₁-Ix₂)-l/2*(Iy₁-Iy₂) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg hi1,abs_of_nonneg hi2])) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg hi3,abs_of_nonneg hi4])) (abs_nonneg _))
  rw [hS₁,hS₂]
  have h1 := mul_nonneg (abs_nonneg (r/2)) (add_nonneg hi3 hi4)
  have h2 := mul_nonneg (abs_nonneg (l/2)) (add_nonneg hi1 hi2)
  nlinarith [hdx,hdy,hdW,hS₁,hS₂]

/-- A bounded random width converging to zero annihilates the stopped
expectation estimate at a two-sided corner. The conclusion is the actual
almost sure equality of the tested variables. -/
theorem corner_expectation_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Integrable f P) (hf₀ : ∀ᵐ ω ∂P, 0 ≤ f ω)
    {s : ℕ → Ω → ℝ} (hs : ∀ n, Measurable (s n))
    {A K α : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hα : α < 1)
    (hs₀ : ∀ n ω, 0 ≤ s n ω) (hsA : ∀ n ω, s n ω ≤ A)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => s n ω) atTop (𝓝 0))
    (hest : ∀ n, (∫ ω, f ω ∂P) ≤ K*∫ ω, (s n ω)^(1-α) ∂P) :
    ∀ᵐ ω ∂P, f ω = 0 := by
  have hpow : 0 < 1-α := by linarith
  have hconv : Tendsto (fun n => ∫ ω, (s n ω)^(1-α) ∂P) atTop (𝓝 0) := by
    have ht : ∀ᵐ ω ∂P, Tendsto (fun n => (s n ω)^(1-α)) atTop (𝓝 ((0:ℝ)^(1-α))) :=
      hlim.mono fun ω hw => ((Real.continuousAt_rpow_const 0 (1-α)
        (Or.inr hpow.le)).tendsto.comp hw)
    have hh := tendsto_integral_of_dominated_convergence (fun _ => A^(1-α))
      (fun n => ((hs n).pow_const _).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => by
         rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hs₀ n ω) _)]
         exact Real.rpow_le_rpow (hs₀ n ω) (hsA n ω) hpow.le) ht
    simpa only [Real.zero_rpow hpow.ne',integral_zero] using hh
  have hle : (∫ ω, f ω ∂P) ≤ 0 := by
    have hh := hconv.const_mul K
    have hbound := le_of_tendsto_of_tendsto' tendsto_const_nhds hh (fun n => hest n)
    simpa only [mul_zero] using hbound
  have hz : (∫ ω, f ω ∂P) = 0 := le_antisymm hle (integral_nonneg_of_ae hf₀)
  exact (integral_eq_zero_iff_of_nonneg_ae hf₀ hf).1 hz

end IGBlueprint.Lib.N21_1Pair
