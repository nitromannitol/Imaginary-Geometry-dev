import IGBlueprint.Lib.N21_1DiskAngleDeriv
import IGBlueprint.Lib.N21_1DiskMeanSew

set_option autoImplicit false
noncomputable section

open Complex Set
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- The harmonic profile is the imaginary part of the sum of the
analytic labelled terms, with the driver of weight two. -/
theorem word_harmonic_angle_terms (a : CircleWord) (q C : ℝ) (z : ℂ) :
    a.harmonic q C z=C+(diskAngleTerm q 2 a.w z+∑ i : a.Idx,diskAngleTerm q (a.ρ i) (a.v i) z).im := by
  rw [Complex.add_im,Complex.im_sum,diskAngleTerm_im]
  simp_rw [diskAngleTerm_im]
  unfold CircleWord.harmonic
  rw [Finset.sum_sub_distrib]
  have he : (∑ i : a.Idx,-(a.ρ i)*a.v i/(2*Real.sqrt q))=
      -(∑ i : a.Idx,a.ρ i*a.v i)/(2*Real.sqrt q) := by
    rw [← Finset.sum_div,← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  ring

/-- The actual surviving harmonic mean has the complex form used by
Itô's formula. The original labeled paths occur with their original
weights, and both analytic derivative logarithms retain the frozen
normalization at the target. -/
theorem radial_survivorMean_complex (r : Radial) (a : CircleWord) (q b C : ℝ) (t : ℝ≥0) (z : ℂ) :
    r.survivorMean a q b C t z=C+(
      diskAngleTerm q 2 (r.W t) (r.g t z)+∑ i : a.Idx,diskAngleTerm q (a.ρ i) (r.V i.val t) (r.g t z)+
      ((a.strength q:ℂ)+(b:ℂ)*I)*logRatio (r.dom t) (r.g t) t z-
        (chi q:ℂ)*logDeriv (r.dom t) (r.g t) t z).im := by
  unfold Radial.survivorMean
  dsimp only
  rw [word_harmonic_angle_terms]
  rw [← Equiv.sum_comp (cutLabel r a t)]
  simp only [cutLabel_ρ,cutLabel_v]
  change C+(diskAngleTerm q 2 (r.W t) (r.g t z)+∑ i : a.Idx,diskAngleTerm q (a.ρ i) (r.V i.val t) (r.g t z)).im+
    a.strength q*(logRatio (r.dom t) (r.g t) t z).im-chi q*(logDeriv (r.dom t) (r.g t) t z).im+
      b*(logRatio (r.dom t) (r.g t) t z).re=_
  simp only [Complex.sub_im,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,mul_one,zero_mul,zero_add,add_zero]
  ring

end IGBlueprint.Lib.N21_1Pair
