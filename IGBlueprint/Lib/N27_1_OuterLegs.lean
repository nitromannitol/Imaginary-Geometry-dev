import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1_HalfBounds
import IGBlueprint.Lib.N27_1_Outward

/-! Node 27.1, card 55: the vertical and diagonal legs of the escape path. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem OuterLegs {p : ℂ} (ht : dist p Complex.I = 1/2)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hsp : 0 ≤ s*p.re) :
    let a := p.re + s
    let v : ℝ → ℂ := fun t => (a : ℂ) + (t : ℂ)*Complex.I
    (∀ t ∈ Icc (1/4 : ℝ) p.im, v t ∈ freeSide s) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, (t : ℂ)*v (1/4) ∈ freeSide s) := by
  intro a v
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have ha : 1 ≤ s * a := by
    have : s * a = s * p.re + 1 := by
      show s * (p.re + s) = _
      linear_combination hs2
    linarith
  have hvre : ∀ t, (v t).re = a := fun t => by
    simp only [v, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hvim : ∀ t, (v t).im = t := fun t => by
    simp only [v, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hfar : ∀ z : ℂ, z.re = a → 1/2 < dist z Complex.I := by
    intro z hz
    by_contra h
    have hb := HalfBounds (mem_closedBall.2 (not_lt.1 h))
    rw [hz] at hb
    rcases hs with rfl | rfl
    · linarith [hb.2.1]
    · linarith [hb.1]
  refine ⟨fun t ht' => ?_, fun t ht' => ?_⟩
  · refine ⟨?_, ?_, hfar _ (hvre t)⟩
    · rw [hvim]
      linarith [ht'.1]
    · rw [hvre]
      linarith
  · have h1 : ((t:ℂ) * v (1/4)).re = t * a := by
      rw [Complex.re_ofReal_mul, hvre]
    have h2 : ((t:ℂ) * v (1/4)).im = t * (1/4) := by
      rw [Complex.im_ofReal_mul, hvim]
    refine ⟨by rw [h2]; linarith [ht'.1], ?_, ?_⟩
    · rw [h1]
      nlinarith [ht'.1]
    · by_contra h
      have hb := HalfBounds (mem_closedBall.2 (not_lt.1 h))
      rw [h2] at hb
      linarith [hb.2.2.1, ht'.2]

end IGBlueprint.Lib.N27_1
