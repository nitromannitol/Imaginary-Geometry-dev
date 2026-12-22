import IGBlueprint.Lib.N27_1_HalfBounds

/-! Node 27.1, card 227: the three legs of the escape path stay in the disc of radius two. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open TipCut

theorem LegRadius {p : ℂ} (ht : dist p Complex.I = 1/2)
    {σ : ℝ} (hs : σ = 1 ∨ σ = -1) (hsp : 0 ≤ σ*p.re) :
    let v := fun t : ℝ => ((p.re + σ : ℝ) : ℂ) + (t : ℂ)*Complex.I
    (∀ t ∈ Icc (0 : ℝ) 1, ‖p + ((σ*t : ℝ) : ℂ)‖ < 2) ∧
    (∀ t ∈ Icc (1/4 : ℝ) p.im, ‖v t‖ < 2) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ)*v (1/4)‖ < 2 := by
  intro v
  have hσ : σ^2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖p + ((σ*t : ℝ) : ℂ)‖ < 2 := by
    intro t htm
    have hw : ‖Complex.I + ((σ*t : ℝ) : ℂ)‖ < 3/2 := by
      have h2 : ‖Complex.I + ((σ*t : ℝ) : ℂ)‖^2 = (σ*t)^2 + 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp
        ring
      have h3 : (σ*t)^2 ≤ 1 := by
        rw [mul_pow, hσ, one_mul]
        exact pow_le_one₀ htm.1 htm.2
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1
        (by rw [h2]; linarith)
    have h4 : p + ((σ*t : ℝ) : ℂ) = (p - Complex.I) + (Complex.I + ((σ*t : ℝ) : ℂ)) := by ring
    have h5 : ‖p - Complex.I‖ = 1/2 := by rw [← dist_eq_norm]; exact ht
    rw [h4]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  have him : (1/2 : ℝ) ≤ p.im := (HalfBounds (mem_closedBall.2 ht.le)).2.2.1
  have h2 : ∀ t ∈ Icc (1/4 : ℝ) p.im, ‖v t‖ < 2 := by
    intro t htm
    have h3 : ‖v t‖ ≤ ‖p + ((σ*1 : ℝ) : ℂ)‖ := by
      have a1 : ‖v t‖^2 = (p.re + σ)^2 + t^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [v]
        ring
      have a2 : ‖p + ((σ*1 : ℝ) : ℂ)‖^2 = (p.re + σ)^2 + p.im^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp
        ring
      have a3 : t^2 ≤ p.im^2 := pow_le_pow_left₀ (by linarith [htm.1]) htm.2 2
      nlinarith [norm_nonneg (v t), norm_nonneg (p + ((σ*1 : ℝ) : ℂ))]
    exact lt_of_le_of_lt h3 (h1 1 ⟨zero_le_one, le_rfl⟩)
  refine ⟨h1, h2, fun t htm => ?_⟩
  have h3 : ‖v (1/4)‖ < 2 := h2 (1/4) ⟨le_rfl, by linarith⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htm.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) htm.2) h3

end IGBlueprint.Lib.N27_1
