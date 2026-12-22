import IGBlueprint.Lib.N27_1_TipInteger

/-! Node 27.1, card 176. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric

theorem TipAnchorOnce {e y : PlaneRay} {T : ℝ} {σ : ℝ ≃o ℝ} {α : ℂ → ℝ}
    (he : ContinuousOn e.tipLog (Iic T)) (hy : ContinuousOn y.tipLog (Iic (σ T)))
    (ha : ContinuousOn (fun s => α (y.η (σ s))) (Iic T))
    (h : ∀ s ≤ T, e.atTip s ∧ y.atTip (σ s) ∧ e.η s ≠ 0 ∧ y.η (σ s) ≠ 0 ∧
      ArgOf (α (y.η (σ s))) (e.η s / y.η (σ s)))
    (hz : ∃ s ≤ T, |(e.tipLog s).im - ((y.tipLog (σ s)).im + α (y.η (σ s)))| < π) :
    ∀ s ≤ T, (e.tipLog s).im = (y.tipLog (σ s)).im + α (y.η (σ s)) := by
  obtain ⟨n, hn⟩ := TipInteger he hy ha h
  obtain ⟨s0, hs0, hlt⟩ := hz
  have hn0 : n = 0 := by
    by_contra hne
    rw [hn s0 hs0, abs_mul] at hlt
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2 : |fullTurn| = 2 * π := by
      rw [fullTurn, abs_of_pos Real.two_pi_pos]
    rw [h2] at hlt
    nlinarith [Real.pi_pos]
  intro s hs
  have := hn s hs
  rwa [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at this

end IGBlueprint.Lib.N27_1
