import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1_HalfBounds

/-! Node 27.1, card 54: the first, horizontal leg of the escape path. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

/-- The open region on side `s` of the imaginary axis, outside the disc of radius 1/2 about `i`. -/
def freeSide (s : ℝ) : Set ℂ :=
  {z | 0 < z.im ∧ 0 < s*z.re ∧ 1/2 < dist z Complex.I}

theorem Outward {p : ℂ} (ht : dist p Complex.I = 1/2)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hsp : 0 ≤ s*p.re) :
    ∀ t ∈ Ioc (0 : ℝ) 1, p + ((s*t : ℝ) : ℂ) ∈ freeSide s := by
  intro t ht'
  have hb := HalfBounds (mem_closedBall.2 ht.le)
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 : s * (p + ((s*t : ℝ) : ℂ)).re = s * p.re + t := by
    rw [Complex.add_re, Complex.ofReal_re]
    linear_combination t * hs2
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.add_im, Complex.ofReal_im]
    linarith [hb.2.2.1]
  · rw [h1]
    linarith [ht'.1]
  · have e : ∀ z : ℂ, dist z Complex.I ^ 2 = z.re^2 + (z.im - 1)^2 := by
      intro z
      rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im, Complex.I_im]
      ring
    have h2 := e p
    rw [ht] at h2
    have h3 := e (p + ((s*t : ℝ) : ℂ))
    rw [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero] at h3
    have h4 : (p.re + s*t)^2 = p.re^2 + 2*(s*p.re)*t + t^2 := by linear_combination t^2 * hs2
    have h5 : (1/2 : ℝ)^2 < dist (p + ((s*t : ℝ) : ℂ)) Complex.I ^ 2 := by
      rw [h3, h4]
      nlinarith [mul_nonneg hsp ht'.1.le, pow_pos ht'.1 2]
    exact (pow_lt_pow_iff_left₀ (by norm_num) dist_nonneg two_ne_zero).1 h5

end IGBlueprint.Lib.N27_1
