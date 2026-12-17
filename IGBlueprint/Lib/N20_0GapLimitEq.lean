import IGBlueprint.Lib.N20_0GapShifts

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

/-- A pullback limit coincides after a cut with any solution driven by the same
future noise and started at the limiting gap. -/
theorem gapPullback_eq_solution_from {q ρ μ : ℝ} (hρ : -2 ≤ ρ) {B : ℝ → ℝ}
    {X : ℕ → ℝ → ℝ} (hX : GapPullbackFamily q ρ μ B X) {G : ℝ → ℝ}
    (hG : ∀ s, Tendsto (fun n => X n s) atTop (𝓝 (G s)))
    {s : ℝ} {Y : Angle}
    (hY : GapEq q ρ μ (fun u : ℝ≥0 => B (s + u) - B s) Y)
    (h₀ : Y 0 = G s) : (fun u : ℝ≥0 => G (s + u)) = Y := by
  funext t
  obtain ⟨N, hN⟩ := exists_nat_ge (-s)
  have hb : ∀ᶠ n : ℕ in atTop,
      |X n (s + t) - Y t| ≤ Real.exp (-((ρ + 2) / 4) * (t : ℝ)) * |X n s - G s| := by
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hs : -(n : ℝ) ≤ s := by linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]
    have he := GapContraction.gapContraction q ρ μ hρ _ _ _ (hX n s hs) hY 0 t bot_le
    simpa only [NNReal.coe_zero, add_zero, sub_zero, h₀] using he
  have hl := ((hG (s + t)).sub (tendsto_const_nhds (x := Y t))).abs
  have hr := (((hG s).sub (tendsto_const_nhds (x := G s))).abs).const_mul
    (Real.exp (-((ρ + 2) / 4) * (t : ℝ)))
  have hr' : Tendsto (fun n => Real.exp (-((ρ + 2) / 4) * (t : ℝ)) * |X n s - G s|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, mul_zero] using hr
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (le_of_tendsto_of_tendsto hl hr' hb) (abs_nonneg _)))

/-- A pullback is uniquely determined by its common driving increments, whatever
the bounded sided-gap initial data of the finite starts. -/
theorem gapPullback_unique {q ρ μ : ℝ} (hρ : -2 < ρ) {B : ℝ → ℝ} {X Y : ℕ → ℝ → ℝ}
    (hX : GapPullbackFamily q ρ μ B X) (hY : GapPullbackFamily q ρ μ B Y)
    {G H : ℝ → ℝ} (hG : ∀ t, Tendsto (fun n => X n t) atTop (𝓝 (G t)))
    (hH : ∀ t, Tendsto (fun n => Y n t) atTop (𝓝 (H t))) : G = H := by
  funext t
  have hl : Tendsto (fun n : ℝ => Real.exp (-((ρ + 2) / 4) * (t + n)) * (2 * π)) atTop (𝓝 0) := by
    have hρ' : -((ρ + 2) / 4) < 0 := by linarith
    have h := (Real.tendsto_exp_atBot.comp
      ((tendsto_atTop_add_const_left atTop t tendsto_id).const_mul_atTop_of_neg hρ')).mul_const (2 * π)
    simpa only [zero_mul, Function.comp_def, id_eq] using h
  have hr := hl.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N, hN⟩ := exists_nat_ge (-t)
  have hb : ∀ᶠ n : ℕ in atTop,
      |X n t - Y n t| ≤ Real.exp (-((ρ + 2) / 4) * (t + n)) * (2 * π) := by
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hs : -(n : ℝ) ≤ t := by linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]
    have he := GapContraction.gapContraction q ρ μ hρ.le _ _ _
      (hX n (-(n : ℝ)) le_rfl) (hY n (-(n : ℝ)) le_rfl) 0 (t + (n : ℝ)).toNNReal bot_le
    have hco : (↑(t + (n : ℝ)).toNNReal : ℝ) = t + (n : ℝ) := Real.coe_toNNReal _ (by linarith)
    have htime : -(n : ℝ) + (t + (n : ℝ)) = t := by ring
    have hA : X n (-(n : ℝ)) ∈ Icc 0 (2 * π) := by
      simpa only [NNReal.coe_zero, add_zero] using (hX n (-(n : ℝ)) le_rfl).2.1
    have hB : Y n (-(n : ℝ)) ∈ Icc 0 (2 * π) := by
      simpa only [NNReal.coe_zero, add_zero] using (hY n (-(n : ℝ)) le_rfl).2.1
    have hab : |X n (-(n : ℝ)) - Y n (-(n : ℝ))| ≤ 2 * π := abs_le.2
      ⟨by linarith [hA.1, hB.2], by linarith [hA.2, hB.1]⟩
    exact (by simpa only [hco, htime, NNReal.coe_zero, sub_zero, add_zero] using he :
      |X n t - Y n t| ≤ Real.exp (-((ρ + 2) / 4) * (t + n)) *
        |X n (-(n : ℝ)) - Y n (-(n : ℝ))|).trans
          (mul_le_mul_of_nonneg_left hab (Real.exp_pos _).le)
  have := le_of_tendsto_of_tendsto ((hG t).sub (hH t)).abs hr hb
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))

end IGBlueprint.Lib.N20_0
