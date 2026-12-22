import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1_HalfBounds

/-! Node 27.1, card 53: the cut from the extreme point on the side opposite the tip. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem OppositeCut {K : Set ℂ} {p : ℂ} (hc : IsCompact K) (hi : Complex.I ∈ K)
    (hk : K ⊆ closedBall Complex.I (1/2)) (hp : p ∈ K) (ht : dist p Complex.I = 1/2)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hsp : 0 ≤ s*p.re) :
    ∃ q ∈ K, q ≠ p ∧ 0 < q.im ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, seg q (-6*s) t ∉ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, s * (seg q (-6*s) t).re ≤ 0) ∧
      (seg q (-6*s) 1).re ≠ 0 := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨q, hqK, hqmin, hq0, hqp⟩ :
      ∃ q ∈ K, (∀ z ∈ K, s * q.re ≤ s * z.re) ∧ s * q.re ≤ 0 ∧ q ≠ p := by
    obtain ⟨q, hq, hmin⟩ := hc.exists_isMinOn ⟨p, hp⟩
      (continuous_const.mul Complex.continuous_re : Continuous fun z : ℂ => s * z.re).continuousOn
    by_cases h : s * q.re < 0
    · refine ⟨q, hq, fun z hz => hmin hz, h.le, fun e => ?_⟩
      rw [e] at h
      exact absurd hsp (not_le.2 h)
    · refine ⟨Complex.I, hi, fun z hz => ?_, by simp, fun e => ?_⟩
      · have h1 : s * q.re ≤ s * z.re := hmin hz
        simp only [Complex.I_re, mul_zero]
        linarith
      · rw [← e, dist_self] at ht
        norm_num at ht
  have him : 0 < q.im := by
    have := (HalfBounds (hk hqK)).2.2.1
    linarith
  have hre : ∀ t : ℝ, s * (seg q (-6*s) t).re = s * q.re - 6 * t * q.im := by
    intro t
    rw [seg_re]
    linear_combination (-(6 * t * q.im)) * hs2
  refine ⟨q, hqK, hqp, him, fun t ht' hmem => ?_, fun t ht' => ?_, fun h => ?_⟩
  · have h1 := hqmin _ hmem
    rw [hre] at h1
    nlinarith [mul_pos ht'.1 him]
  · rw [hre]
    nlinarith [mul_nonneg ht'.1 him.le]
  · have h1 := hre 1
    rw [h, mul_zero] at h1
    linarith

end IGBlueprint.Lib.N27_1
