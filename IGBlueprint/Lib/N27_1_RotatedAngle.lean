import IGBlueprint.Lib.N27_1_PrincipalAngle

/-! 27.1: the angle read after a quarter turn. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem RotatedAngle {z : ℂ} (hz : z ≠ 0) :
    ArgOf ((Complex.I*z).arg - π/2) z ∧
    (z.im < 0 → (Complex.I*z).arg - π/2 = z.arg) ∧
    (0 < z.im → 0 < z.re → (Complex.I*z).arg - π/2 = z.arg) ∧
    (0 < z.im → z.re < 0 → (Complex.I*z).arg - π/2 + 2*π = z.arg) := by
  have hI : Complex.I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz
  have h1 : ArgOf ((Complex.I * z).arg - π / 2) z := by
    have h := N4_2.argOf_div hI Complex.I_ne_zero
    rwa [Complex.arg_I, mul_div_cancel_left₀ z Complex.I_ne_zero] at h
  have hre : (Complex.I * z).re = -z.im := by simp
  have him : (Complex.I * z).im = z.re := by simp
  have hz2 := argOf_arg hz
  refine ⟨h1, fun h => ?_, fun h hr => ?_, fun h hr => ?_⟩
  · have h2 : |(Complex.I * z).arg| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hre]; linarith))
    have h3 := Complex.neg_pi_lt_arg z
    have h4 := Complex.arg_le_pi z
    refine N5_3LiftEdge.eq_of_argOf_of_abs_sub_lt h1 hz2 ?_
    rw [abs_lt] at h2 ⊢
    constructor <;> linarith [h2.1, h2.2, Real.pi_pos]
  · have h2 : 0 ≤ (Complex.I * z).arg := Complex.arg_nonneg_iff.2 (by rw [him]; exact hr.le)
    have h3 := Complex.arg_le_pi (Complex.I * z)
    have h4 : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 h.le
    have h5 := Complex.arg_le_pi z
    refine N5_3LiftEdge.eq_of_argOf_of_abs_sub_lt h1 hz2 ?_
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos]
  · have h2 : (Complex.I * z).arg < 0 := Complex.arg_neg_iff.2 (by rw [him]; exact hr)
    have h3 := Complex.neg_pi_lt_arg (Complex.I * z)
    have h4 : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 h.le
    have h5 := Complex.arg_le_pi z
    have hturn : ArgOf ((Complex.I * z).arg - π / 2 + 2 * π) z := by
      have h2pi : ArgOf (2 * π) 1 := by
        refine ⟨one_ne_zero, ?_⟩
        unfold IGBlueprint.cis
        push_cast
        rw [Complex.exp_two_pi_mul_I]
        simp
      have h := N4_5X.argOf_mul h1 h2pi
      rwa [mul_one] at h
    refine N5_3LiftEdge.eq_of_argOf_of_abs_sub_lt hturn hz2 ?_
    rw [abs_lt]
    constructor <;> linarith [Real.pi_pos]

end IGBlueprint.Lib.N27_1
