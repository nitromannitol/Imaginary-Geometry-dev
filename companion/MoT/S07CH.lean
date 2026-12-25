import InteractingSLE.Stochastic.ItoAdapted
import Mathlib
import MoT.S07CB

/-!
# 7.3, part H: the exponential is a martingale (drift of bounded mass)

`Dat 𝓕 B ζ K`: a Brownian motion of `𝓕` with continuous paths from `0`, and a progressive `ζ` with `∫ |ζ| ≤ K`.
The driver is `W_s = γ B_s - r ∫₀ˢ ζ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Ito
open scoped NNReal

namespace MoT.S07C

/-- The driver. -/
def drv (γ r : ℝ) (β ζ : ℝ → ℝ) (s : ℝ) : ℝ := γ * β s - r * ∫ x in (0 : ℝ)..s, ζ x

theorem drv_cont {γ r : ℝ} {β ζ : ℝ → ℝ} (hβ : Continuous β) (hζ : Integrable ζ) : Continuous (drv γ r β ζ) :=
  (continuous_const.mul hβ).sub (continuous_const.mul
    (intervalIntegral.continuous_primitive (fun _ _ => hζ.intervalIntegrable) 0))

theorem cell_of {γ r : ℝ} {β ζ : ℝ → ℝ} {a b o M : ℝ} (hβ : Continuous β) (hζ : Integrable ζ) (h0 : 0 ≤ a)
    (hab : a ≤ b) (ho : ∀ s ∈ Icc a b, |β s - β a| ≤ o) (hM : wt ζ a b ≤ M) :
    Cell γ r (drv γ r β ζ) β ζ a b o M where
  a0 := h0
  ab := hab
  contW := drv_cont hβ hζ
  drive s _ := by
    have h := intervalIntegral.integral_interval_sub_left (hζ.intervalIntegrable (a := 0) (b := s))
      (hζ.intervalIntegrable (a := 0) (b := a))
    rw [drv, drv, ← h]
    ring
  int := hζ.intervalIntegrable
  osc := ho
  mass := hM

/-! ### The sums over the grids, along one path -/

/-- `x + ∫₀ˣ |ζ|`. -/
def clk (ζ : ℝ → ℝ) (x : ℝ) : ℝ := x + ∫ y in (0 : ℝ)..x, |ζ y|

theorem wt_eq {ζ : ℝ → ℝ} (hζ : Integrable ζ) (a b : ℝ) : wt ζ a b = clk ζ b - clk ζ a := by
  rw [wt, clk, clk, ← intervalIntegral.integral_interval_sub_left (hζ.abs.intervalIntegrable (a := 0) (b := b))
    hζ.abs.intervalIntegrable]
  ring

theorem clk_cont {ζ : ℝ → ℝ} (hζ : Integrable ζ) : Continuous (clk ζ) :=
  continuous_id.add (intervalIntegral.continuous_primitive (fun _ _ => hζ.abs.intervalIntegrable) 0)

theorem wt_le {ζ : ℝ → ℝ} (hζ : Integrable ζ) {K : ℝ} (hK : ∫ x, |ζ x| ≤ K) {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbt : b ≤ t) : wt ζ a b ≤ t + K := by
  have : ∫ x in a..b, |ζ x| ≤ ∫ x, |ζ x| := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral hζ.abs (Eventually.of_forall fun _ => abs_nonneg _)
  rw [wt]; linarith

variable {s t : ℝ≥0}

theorem sum_wt {ζ : ℝ → ℝ} (hζ : Integrable ζ) (hst : s ≤ t) {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.range n, wt ζ (unifGrid s t n k) (unifGrid s t n (k + 1)) = wt ζ s t := by
  simp only [wt_eq hζ]
  rw [Finset.sum_range_sub (f := fun k => clk ζ (unifGrid s t n k)), unifGrid_self hst hn, unifGrid_zero hst]

theorem path_excess {β ζ : ℝ → ℝ} (hβ : Continuous β) (hζ : Integrable ζ) {K C : ℝ} (hK : ∫ x, |ζ x| ≤ K)
    (hst : s ≤ t) (hC : 0 ≤ C) {ρ : ℕ → ℕ → ℝ}
    (hρ : ∀ n k, 0 < n → k < n → ∀ o, (∀ x ∈ Icc (unifGrid s t n k : ℝ) (unifGrid s t n (k + 1)),
      |β x - β (unifGrid s t n k)| ≤ o) → |ρ n k| ≤ C * err β ζ (unifGrid s t n k) (unifGrid s t n (k + 1)) o) :
    (∀ n, 0 < n → ∑ k ∈ Finset.range n, max (|ρ n k| -
      C * |β (unifGrid s t n (k + 1)) - β (unifGrid s t n k)| ^ 3) 0 ≤ C * (t + K)) ∧
    Tendsto (fun n => ∑ k ∈ Finset.range n, max (|ρ n k| -
      C * |β (unifGrid s t n (k + 1)) - β (unifGrid s t n k)| ^ 3) 0) atTop (𝓝 0) := by
  have hg0 : ∀ n k, (0 : ℝ) ≤ unifGrid s t n k := fun n k => (unifGrid s t n k).coe_nonneg
  have hgs : ∀ n k, (unifGrid s t n k : ℝ) ≤ unifGrid s t n (k + 1) := fun n k =>
    NNReal.coe_le_coe.2 (unifGrid_le_succ hst n k)
  have hgt : ∀ n k, 0 < n → k ≤ n → (unifGrid s t n k : ℝ) ≤ t := fun n k hn hk =>
    NNReal.coe_le_coe.2 (unifGrid_le hst hn hk)
  have hw0 : ∀ n k, 0 ≤ wt ζ (unifGrid s t n k) (unifGrid s t n (k + 1)) := fun n k =>
    add_nonneg (sub_nonneg.2 (hgs n k)) (intervalIntegral.integral_nonneg (hgs n k) fun _ _ => abs_nonneg _)
  -- the general bound
  have key : ∀ n, 0 < n → ∀ o η : ℝ, 0 ≤ η → (∀ k < n, ∀ x ∈ Icc (unifGrid s t n k : ℝ) (unifGrid s t n (k + 1)),
      |β x - β (unifGrid s t n k)| ≤ o) → (∀ k < n, mm ζ (unifGrid s t n k) (unifGrid s t n (k + 1)) o ≤ η) →
      ∑ k ∈ Finset.range n, max (|ρ n k| - C * |β (unifGrid s t n (k + 1)) - β (unifGrid s t n k)| ^ 3) 0 ≤
        C * (t + K) * η := by
    intro n hn o η hη ho hm
    calc _ ≤ ∑ k ∈ Finset.range n, C * η * wt ζ (unifGrid s t n k) (unifGrid s t n (k + 1)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_range.1 hk
          have h1 := hρ n k hn hk' o (ho k hk')
          have h2 := mul_le_mul_of_nonneg_left (hm k hk') (hw0 n k)
          have h3 := mul_le_mul_of_nonneg_left h2 hC
          have h4 := mul_nonneg (mul_nonneg hC hη) (hw0 n k)
          rw [err] at h1
          exact max_le (by linarith) h4
      _ = C * η * wt ζ s t := by rw [← Finset.mul_sum, sum_wt hζ hst hn]
      _ ≤ C * η * (t + K) := mul_le_mul_of_nonneg_left
          (wt_le hζ hK s.coe_nonneg (NNReal.coe_le_coe.2 hst) le_rfl) (mul_nonneg hC hη)
      _ = _ := by ring
  constructor
  · intro n hn
    obtain ⟨S, hS⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn hβ.continuousOn
    have h := key n hn (2 * S) 1 zero_le_one (fun k hk x hx => ?_) fun k _ => min_le_left _ _
    · simpa using h
    · have a1 := hS x ⟨(hg0 n k).trans hx.1, hx.2.trans (hgt n (k + 1) hn hk)⟩
      have a2 := hS _ ⟨hg0 n k, hgt n k hn hk.le⟩
      rw [Real.norm_eq_abs] at a1 a2
      exact (abs_sub _ _).trans (by linarith)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have htK : 0 ≤ C * (t + K) := mul_nonneg hC (add_nonneg t.coe_nonneg
      ((integral_nonneg fun _ => abs_nonneg _).trans hK))
    set η := ε / (2 * (C * (t + K) + 1)) with hη
    have hη0 : 0 < η := by positivity
    have uc1 := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc (a := (0 : ℝ)) (b := t)).uniformContinuousOn_of_continuous
      hβ.continuousOn) (η / 2) (by positivity)
    have uc2 := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc (a := (0 : ℝ)) (b := t)).uniformContinuousOn_of_continuous
      (clk_cont hζ).continuousOn) (η / 2) (by positivity)
    obtain ⟨d1, hd1, h1⟩ := uc1
    obtain ⟨d2, hd2, h2⟩ := uc2
    obtain ⟨N, hN⟩ := exists_nat_gt (((t : ℝ) - s) / min d1 d2)
    refine ⟨N + 1, fun n hn => ?_⟩
    have hn0 : 0 < n := by omega
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hd : 0 < min d1 d2 := lt_min hd1 hd2
    have hmesh : ((t : ℝ) - s) / n < min d1 d2 := by
      rw [div_lt_iff₀ hd] at hN
      rw [div_lt_iff₀ hn0']
      have : (N : ℝ) < n := by exact_mod_cast (by omega : N < n)
      nlinarith
    have hdist : ∀ k < n, ∀ x ∈ Icc (unifGrid s t n k : ℝ) (unifGrid s t n (k + 1)),
        dist x (unifGrid s t n k) < min d1 d2 := fun k _ x hx => by
      have := unifGrid_succ_sub hst n k
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx.1)]
      linarith [hx.2]
    have hmem : ∀ k < n, ∀ x ∈ Icc (unifGrid s t n k : ℝ) (unifGrid s t n (k + 1)), x ∈ Icc (0 : ℝ) t :=
      fun k hk x hx => ⟨(hg0 n k).trans hx.1, hx.2.trans (hgt n (k + 1) hn0 hk)⟩
    have h := key n hn0 (η / 2) η hη0.le
      (fun k hk x hx => (h1 x (hmem k hk x hx) _ (hmem k hk _ ⟨le_rfl, hgs n k⟩)
        ((hdist k hk x hx).trans_le (min_le_left _ _))).le) fun k hk => by
        have h3 := h2 _ (hmem k hk _ ⟨hgs n k, le_rfl⟩) _ (hmem k hk _ ⟨le_rfl, hgs n k⟩)
          ((hdist k hk _ ⟨hgs n k, le_rfl⟩).trans_le (min_le_right _ _))
        rw [Real.dist_eq, ← wt_eq hζ] at h3
        exact (min_le_right _ _).trans (by linarith [le_abs_self (wt ζ (unifGrid s t n k) (unifGrid s t n (k + 1)))])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    refine h.trans_lt ?_
    rw [hη, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

end MoT.S07C
