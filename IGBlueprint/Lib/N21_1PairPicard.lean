import IGBlueprint.Lib.N21_1PairCompare
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- Iteration with an integrated Lipschitz bound gives factorial decay of
successive differences on the original time interval. -/
theorem picard_factorial_bound_norm {E : Type*} [NormedAddCommGroup E] {T L C : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hC : 0 ≤ C)
    {Y : ℕ → ℝ → E} (hc : ∀ n, Continuous (Y n))
    (h0 : ∀ t ∈ Icc 0 T, ‖Y 1 t - Y 0 t‖ ≤ C)
    (hstep : ∀ n t, t ∈ Icc 0 T → ‖Y (n+2) t - Y (n+1) t‖ ≤
      L * ∫ u in (0 : ℝ)..t, ‖Y (n+1) u - Y n u‖) :
    ∀ n t, t ∈ Icc 0 T → ‖Y (n+1) t - Y n t‖ ≤ C * (L * t)^n / (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simpa using h0 t ht
  | succ n ih =>
    intro t ht
    have hc1 : Continuous (fun u => ‖Y (n+1) u - Y n u‖) := ((hc _).sub (hc _)).norm
    have hc2 : Continuous (fun u : ℝ => C * (L * u)^n / (n.factorial : ℝ)) := by fun_prop
    have hi : (∫ u in (0 : ℝ)..t, ‖Y (n+1) u - Y n u‖) ≤
        ∫ u in (0 : ℝ)..t, C * (L * u)^n / (n.factorial : ℝ) :=
      intervalIntegral.integral_mono_on ht.1 (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
        (fun u hu => ih u ⟨hu.1, hu.2.trans ht.2⟩)
    have he : L * (∫ u in (0 : ℝ)..t, C * (L * u)^n / (n.factorial : ℝ)) =
        C * (L * t)^(n+1) / ((n+1).factorial : ℝ) := by
      rw [show (fun u : ℝ => C * (L * u)^n / (n.factorial : ℝ)) =
          fun u => (C * L^n / (n.factorial : ℝ)) * u^n by
            funext u; rw [mul_pow]; ring,
        intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow, pow_succ L]
      have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    exact (hstep n t ht).trans ((mul_le_mul_of_nonneg_left hi hL).trans_eq he)

/-- Uniform convergence of the factorial iteration in a complete normed additive group. -/
theorem picard_converges_norm {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {Y : ℕ → ℝ → E} (hc : ∀ n, Continuous (Y n))
    (hstep : ∀ n t, t ∈ Icc 0 T → ‖Y (n+2) t - Y (n+1) t‖ ≤
      L * ∫ u in (0 : ℝ)..t, ‖Y (n+1) u - Y n u‖) :
    ∃ y : ℝ → E, Continuous y ∧ TendstoUniformlyOn Y y atTop (Icc 0 T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) T) (((hc 1).sub (hc 0)).continuousOn)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl,hT⟩)
  have h0 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖Y 1 t - Y 0 t‖ ≤ C := hC t ht
  have hb := picard_factorial_bound_norm hT hL hC0 hc h0 hstep
  let c (t : ℝ) := min T (max 0 t)
  let U (n : ℕ) (t : ℝ) : E := Y (n+1) (c t) - Y n (c t)
  let y (t : ℝ) : E := Y 0 (c t) + ∑' n, U n t
  have hcc : Continuous c := continuous_const.min (continuous_const.max continuous_id)
  have hcm (t : ℝ) : c t ∈ Icc 0 T := ⟨le_min hT (le_max_left _ _), min_le_left _ _⟩
  have hce (t : ℝ) (ht : t ∈ Icc 0 T) : c t = t := by simp [c, max_eq_right ht.1, min_eq_right ht.2]
  have hs : Summable (fun n : ℕ => C * (L * T)^n / (n.factorial : ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (L*T)).mul_left C
  have hUb (n : ℕ) (t : ℝ) : ‖U n t‖ ≤ C * (L * T)^n / (n.factorial : ℝ) := by
    exact (hb n (c t) (hcm t)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hL (hcm t).1)
        (mul_le_mul_of_nonneg_left (hcm t).2 hL) n) hC0) (by positivity))
  have hyc : Continuous y := ((hc 0).comp hcc).add
    (continuous_tsum (fun n => ((hc (n+1)).comp hcc).sub ((hc n).comp hcc)) hs hUb)
  have hconv := tendstoUniformly_tsum_nat hs hUb
  refine ⟨y,hyc,Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 hconv δ hδ] with n hn t ht
  have hsum : Y n t = Y 0 (c t) + ∑ k ∈ Finset.range n, U k t := by
    dsimp only [U]
    rw [Finset.sum_range_sub (fun k => Y k (c t)), hce t ht]
    abel
  rw [hsum]
  change dist (Y 0 (c t) + ∑' n, U n t) (Y 0 (c t) + ∑ k ∈ Finset.range n, U k t) < δ
  simpa only [dist_eq_norm, add_sub_add_left_eq_sub] using hn t

/-- Real-valued specialization of the factorial bound. -/
theorem picard_factorial_bound {T L C : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hC : 0 ≤ C)
    {Y : ℕ → ℝ → ℝ} (hc : ∀ n, Continuous (Y n))
    (h0 : ∀ t ∈ Icc 0 T, |Y 1 t - Y 0 t| ≤ C)
    (hstep : ∀ n t, t ∈ Icc 0 T → |Y (n+2) t - Y (n+1) t| ≤
      L * ∫ u in (0 : ℝ)..t, |Y (n+1) u - Y n u|) :
    ∀ n t, t ∈ Icc 0 T → |Y (n+1) t - Y n t| ≤ C * (L * t)^n / (n.factorial : ℝ) := by
  simpa only [Real.norm_eq_abs] using picard_factorial_bound_norm hT hL hC hc
    (by simpa only [Real.norm_eq_abs] using h0) (by simpa only [Real.norm_eq_abs] using hstep)

/-- Real-valued specialization of uniform Picard convergence. -/
theorem picard_converges {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {Y : ℕ → ℝ → ℝ} (hc : ∀ n, Continuous (Y n))
    (hstep : ∀ n t, t ∈ Icc 0 T → |Y (n+2) t - Y (n+1) t| ≤
      L * ∫ u in (0 : ℝ)..t, |Y (n+1) u - Y n u|) :
    ∃ y : ℝ → ℝ, Continuous y ∧ TendstoUniformlyOn Y y atTop (Icc 0 T) := by
  exact picard_converges_norm hT hL hc (by simpa only [Real.norm_eq_abs] using hstep)

end IGBlueprint.Lib.N21_1Pair
