import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_RemoveZero

set_option autoImplicit false

/-! 9.3/56. The explicit argument of the Cayley coordinate on a closed bank. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra
open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

theorem BankAngle (s : Side) :
    ∃ A : Sph → ℝ, ContinuousOn A (s.physicalRay ∪ {pt 0,pole}) ∧ A (pt 0) = -s.sign * π ∧
      A pole = 0 ∧
      ∀ z ∈ (s.physicalRay ∪ {pt 0,pole}), ArgOf (A z) (value (HydroBdry.T z)) := by
  have hsq : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have hsub : (s.physicalRay ∪ {pt 0,pole}) ⊆ closure half := by
    rintro z (⟨x, _, rfl⟩ | h | h)
    · exact N4_5J.realPt_mem_closure x
    · rw [h]; simpa [realPt] using N4_5J.realPt_mem_closure 0
    · rw [mem_singleton_iff.1 h]; exact N1_1.pole_mem_closure_half
  have hreal : ∀ x : ℝ, 0 ≤ s.sign * x →
      value (HydroBdry.T (pt x)) = QuantumZipper.CA.cayley x := by
    intro x _
    have hx : (x:ℂ) + Complex.I ≠ 0 :=
      QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
    rw [HydroBdry.T_pt hx]
    rfl
  have h1 : value (HydroBdry.T pole) = 1 := by rw [HydroBdry.T_pole]; rfl
  refine ⟨fun z => -s.sign * Real.arccos (value (HydroBdry.T z)).re, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn
      (Complex.continuous_re.comp_continuousOn (continuousOn_value_T.mono hsub)))
  · have h0 : value (HydroBdry.T (pt 0)) = -1 := by
      have h := hreal 0 (by simp)
      rw [Complex.ofReal_zero] at h
      rw [h]
      simp [QuantumZipper.CA.cayley]
    simp [h0, Real.arccos_neg_one]
  · simp [h1, Real.arccos_one]
  · intro z hz
    have hcases : z = pole ∨ ∃ x : ℝ, z = pt x ∧ 0 ≤ s.sign * x := by
      rcases hz with ⟨x, hx, rfl⟩ | h | h
      · exact Or.inr ⟨x, rfl, le_of_lt hx⟩
      · exact Or.inr ⟨0, by rw [h]; simp, by simp⟩
      · exact Or.inl (mem_singleton_iff.1 h)
    rcases hcases with rfl | ⟨x, rfl, hx⟩
    · rw [h1]
      refine ⟨one_ne_zero, ?_⟩
      simp [h1, cis, Real.arccos_one]
    · rw [hreal x hx]
      set w := QuantumZipper.CA.cayley x with hw
      have hd : (0:ℝ) < x^2 + 1 := by positivity
      have hxI : (x:ℂ) + Complex.I ≠ 0 :=
        QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
      have hn : Complex.normSq ((x:ℂ) + Complex.I) = x^2 + 1 := by
        simp [Complex.normSq_apply]; ring
      have hre : w.re = (x^2 - 1) / (x^2 + 1) := by
        rw [hw, QuantumZipper.CA.cayley, Complex.div_re, hn]
        simp; ring
      have him : w.im = -(2*x) / (x^2 + 1) := by
        rw [hw, QuantumZipper.CA.cayley, Complex.div_im, hn]
        simp; ring
      have hnorm : ‖w‖ = 1 := by
        have h2 : ‖w‖^2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
          field_simp
          ring
        nlinarith [norm_nonneg w]
      have hw0 : w ≠ 0 := by
        intro h
        rw [h, norm_zero] at hnorm
        exact zero_ne_one hnorm
      have hbound : -1 ≤ w.re ∧ w.re ≤ 1 := by
        have h := Complex.abs_re_le_norm w
        rw [hnorm, abs_le] at h
        exact h
      have hsin : Real.sin (Real.arccos w.re) = 2 * (s.sign * x) / (x^2 + 1) := by
        have h0 : 0 ≤ 2 * (s.sign * x) / (x^2 + 1) := by positivity
        rw [Real.sin_arccos, show 1 - w.re^2 = (2 * (s.sign * x) / (x^2 + 1))^2 from ?_,
          Real.sqrt_sq h0]
        rw [hre, div_pow, div_pow, mul_pow, mul_pow, show s.sign^2 = 1 by rw [pow_two]; exact hsq]
        field_simp
        ring
      have hcos : Real.cos (-s.sign * Real.arccos w.re) = w.re := by
        have h : Real.cos (-s.sign * Real.arccos w.re) = Real.cos (Real.arccos w.re) := by
          cases s <;> simp [Side.sign, Real.cos_neg]
        rw [h, Real.cos_arccos hbound.1 hbound.2]
      have hsin' : Real.sin (-s.sign * Real.arccos w.re) = w.im := by
        have h : Real.sin (-s.sign * Real.arccos w.re)
            = -s.sign * Real.sin (Real.arccos w.re) := by
          cases s <;> simp [Side.sign, Real.sin_neg]
        rw [h, hsin, him]
        have : -s.sign * (2 * (s.sign * x) / (x^2 + 1))
            = -(2 * ((s.sign * s.sign) * x)) / (x^2 + 1) := by ring
        rw [this, hsq, one_mul]
      refine ⟨hw0, ?_⟩
      show w = (‖w‖ : ℂ) * cis (-s.sign * Real.arccos (value (HydroBdry.T (pt x))).re)
      rw [hreal x hx, ← hw, hnorm, Complex.ofReal_one, one_mul, cis, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin', Complex.re_add_im]

end IGBlueprint.Lib.N9_3
