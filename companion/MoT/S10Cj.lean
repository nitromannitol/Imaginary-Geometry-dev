import Mathlib

/-!
# S10, comparison, part j: averages in scale of a quantity with a mean rate
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S10

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem ae_avg [IsProbabilityMeasure P] {F : ℝ × Ω → ℝ} (hF : Measurable F) {C c : ℝ} (hc : 0 < c)
    (h : ∀ s, 0 ≤ s → ∫⁻ ω, ‖F (s, ω)‖ₑ ∂P ≤ ENNReal.ofReal (C * Real.exp (-(c * s)))) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℝ)⁻¹ *
      ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), F (s, ω)) atTop (𝓝 0) := by
  set V : ℕ → Ω → ℝ := fun j ω => ((2 ^ j : ℕ) : ℝ)⁻¹ *
      ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), F (s, ω) with hV
  have hFe : Measurable fun p : ℝ × Ω => ‖F p‖ₑ := hF.enorm
  have hn : ∀ j : ℕ, (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := fun j => by positivity
  have hle : ∀ j : ℕ, ((2 ^ j : ℕ) : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := fun j => by linarith [hn j]
  have hVm : ∀ j, Measurable (V j) := fun j => by
    have h1 : StronglyMeasurable fun ω => ∫ s in Ioc ((2 ^ j : ℕ) : ℝ) (2 * (2 ^ j : ℕ) : ℝ), F (s, ω) :=
      hF.stronglyMeasurable.integral_prod_left'
    simp only [hV]
    simp_rw [intervalIntegral.integral_of_le (hle j)]
    exact h1.measurable.const_mul _
  have hb : ∀ j, ∫⁻ ω, ‖V j ω‖ₑ ∂P ≤ ENNReal.ofReal (|C| * (Real.exp (-c)) ^ j) := by
    intro j
    set n : ℝ := ((2 ^ j : ℕ) : ℝ) with hnj
    have hn0 : 0 < n := hn j
    have h1 : ∀ ω, ‖V j ω‖ₑ ≤ ENNReal.ofReal n⁻¹ * ∫⁻ s in Ioc n (2 * n), ‖F (s, ω)‖ₑ := by
      intro ω
      simp only [hV]
      rw [← hnj, intervalIntegral.integral_of_le (hle j), enorm_mul, Real.enorm_of_nonneg (inv_nonneg.2 hn0.le)]
      exact mul_le_mul' le_rfl (enorm_integral_le_lintegral_enorm _)
    calc ∫⁻ ω, ‖V j ω‖ₑ ∂P ≤ ∫⁻ ω, ENNReal.ofReal n⁻¹ * (∫⁻ s in Ioc n (2 * n), ‖F (s, ω)‖ₑ) ∂P := lintegral_mono h1
      _ = ENNReal.ofReal n⁻¹ * ∫⁻ ω, (∫⁻ s in Ioc n (2 * n), ‖F (s, ω)‖ₑ) ∂P :=
          lintegral_const_mul _ (hFe.lintegral_prod_left')
      _ = ENNReal.ofReal n⁻¹ * ∫⁻ s in Ioc n (2 * n), (∫⁻ ω, ‖F (s, ω)‖ₑ ∂P) := by
          rw [lintegral_lintegral_swap (f := fun ω s => ‖F (s, ω)‖ₑ) (hFe.comp measurable_swap).aemeasurable]
      _ ≤ ENNReal.ofReal n⁻¹ * ∫⁻ s in Ioc n (2 * n), ENNReal.ofReal (|C| * Real.exp (-(c * n))) := by
          refine mul_le_mul' le_rfl (setLIntegral_mono measurable_const fun s hs => ?_)
          refine (h s (hn0.le.trans hs.1.le)).trans (ENNReal.ofReal_le_ofReal ?_)
          refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
          have := mul_le_mul_of_nonneg_left hs.1.le hc.le
          linarith
      _ = ENNReal.ofReal (|C| * Real.exp (-(c * n))) := by
          rw [setLIntegral_const, Real.volume_Ioc, show 2 * n - n = n by ring, mul_comm (ENNReal.ofReal (|C| * _)),
            ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hn0.le), inv_mul_cancel₀ hn0.ne', ENNReal.ofReal_one,
            one_mul]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          rw [← Real.exp_nat_mul]
          refine Real.exp_le_exp.2 ?_
          have h2 : (j : ℝ) ≤ n := by rw [hnj]; exact_mod_cast (Nat.lt_two_pow_self).le
          have := mul_le_mul_of_nonneg_left h2 hc.le
          linarith
  have hsum : ∑' j, ∫⁻ ω, ‖V j ω‖ₑ ∂P ≠ ⊤ := by
    have hq : Summable fun j : ℕ => |C| * (Real.exp (-c)) ^ j :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; linarith)).mul_left _
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hq]
    exact ENNReal.ofReal_ne_top
  rw [← lintegral_tsum fun j => (hVm j).enorm.aemeasurable] at hsum
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum fun j => (hVm j).enorm) hsum] with ω hω
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  exact tendsto_zero_iff_enorm_tendsto_zero.2 h1

end MoT.S10
