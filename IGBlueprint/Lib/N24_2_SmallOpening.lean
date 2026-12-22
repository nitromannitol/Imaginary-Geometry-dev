import IGBlueprint.S24WindowData
import IGBlueprint.Lib.N21_1PairCoincidence
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N23_1SmallCaps
import IGBlueprint.Lib.N23_1AccessAtCut
import IGBlueprint.Lib.N37_3Uniq
import IGBlueprint.Lib.N22_1FiberUniqueRead
import Mathlib.Analysis.Complex.Schwarz
import IGBlueprint.Lib.N21_1PairCodeAtom
import Mathlib.Probability.Kernel.CompProdEqIff

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem small_opening {a : CircleWord} (ha : a.legal) :
    ∃ o : Opening, o.a = a ∧ o.valid ∧ o.R = 1/16 ∧ o.z.im = 1 ∧
      ‖o.z‖ ≤ 2 ∧ 1 ≤ ‖o.poleImage - cis a.w‖ := by
  have hz0 : ∀ r : ℝ, ((r:ℂ) + Complex.I) ≠ 0 := fun r h => by
    have := congrArg Complex.im h
    simp at this
  have hstar : ∀ r : ℝ, star ((r:ℂ) + Complex.I) = (r:ℂ) - Complex.I := fun r => by
    rw [star_add, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
  set bad : Set ℝ := {r | ∃ i : a.Idx,
    cis (a.v i) = cis a.w * star ((r:ℂ)+Complex.I) / ((r:ℂ)+Complex.I)} with hbad
  have hfin : bad.Finite := by
    have h1 : bad = ⋃ i : a.Idx, {r : ℝ |
        cis (a.v i) = cis a.w * star ((r:ℂ)+Complex.I) / ((r:ℂ)+Complex.I)} := by
      ext r
      simp [hbad]
    rw [h1]
    refine finite_iUnion fun i => Set.Subsingleton.finite fun r hr s hs => ?_
    have h : cis a.w * star ((r:ℂ)+Complex.I) / ((r:ℂ)+Complex.I)
        = cis a.w * star ((s:ℂ)+Complex.I) / ((s:ℂ)+Complex.I) := hr.symm.trans hs
    rw [mul_div_assoc, mul_div_assoc] at h
    have h2 := mul_left_cancel₀ (N24_5.cis_ne_zero a.w) h
    rw [div_eq_div_iff (hz0 r) (hz0 s), hstar, hstar] at h2
    have h3 : (2 * Complex.I) * ((r:ℂ) - s) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · exact_mod_cast sub_eq_zero.1 h4
  obtain ⟨r, hr, hrb⟩ := ((Ioo_infinite (by norm_num : (0:ℝ) < 1)).diff hfin).nonempty
  set z : ℂ := (r:ℂ) + Complex.I with hz
  have hmarks : (Opening.word ⟨a, z, 1/16, 0⟩).marks.Finite := by
    unfold Word.marks InteractingSLE.forceJumpSet
    exact ((finite_range _).union (finite_range _)).insert 0
  obtain ⟨x, hx, hxm⟩ :=
    ((Ioo_infinite (by norm_num : (3/32:ℝ) < 1/8)).diff hmarks).nonempty
  have him : z.im = 1 := by simp [hz]
  have hznorm : ‖z‖ ≤ 2 := by
    have h := norm_add_le (r:ℂ) Complex.I
    rw [Complex.norm_real, Complex.norm_I, Real.norm_of_nonneg hr.1.le] at h
    rw [hz]
    linarith [hr.2]
  refine ⟨⟨a, z, 1/16, x⟩, rfl, ⟨ha, by norm_num, ?_, ?_, ?_, hxm⟩, rfl, him, hznorm, ?_⟩
  · show 8 * (1/16 : ℝ) < z.im
    rw [him]
    norm_num
  · intro i h
    exact hrb ⟨i, h⟩
  · show |x| ∈ Ioo (3 * (1/16 : ℝ) / 2) (2 * (1/16))
    rw [abs_of_pos (lt_trans (by norm_num) hx.1)]
    exact ⟨lt_of_eq_of_lt (by norm_num) hx.1, lt_of_lt_of_eq hx.2 (by norm_num)⟩
  · show 1 ≤ ‖cis a.w * star z / z - cis a.w‖
    have hzne : z ≠ 0 := hz0 r
    have h1 : cis a.w * star z / z - cis a.w = cis a.w * (star z - z) / z := by
      field_simp
    have h2 : star z - z = -(2 * Complex.I) := by
      rw [hz, hstar]
      ring
    rw [h1, h2, norm_div, norm_mul, norm_cis, norm_neg, norm_mul, Complex.norm_I]
    rw [le_div_iff₀ (norm_pos_iff.2 hzne)]
    norm_num
    exact hznorm

end IGBlueprint.Lib.N24_2
