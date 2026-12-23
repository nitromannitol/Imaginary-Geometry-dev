import IGBlueprint.Lib.S2_N11_4ProtectedDepart
import IGBlueprint.Lib.N11_3FinStp
import IGBlueprint.Lib.N33_1Fin
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N27_5BankMatch
import IGBlueprint.Lib.N14_4FinPrRead

/-! # Node 11.4: the wall rays `rayC` are simple half chords

`rayC s` is the flank of the protected chord (the chord between the walls) in the join of 11.4. -/

set_option autoImplicit false
open Set

namespace IGBlueprint.Lib.N11_4Jns
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4ProtectedStroke

theorem sign_abs (s : Side) (a : ℝ) : |s.sign * a| = |a| := by cases s <;> simp [Side.sign]

theorem mixed (s : Side) {t u : ℝ} (ht : t ∈ unitInterval) (h : t ≤ 1 / 2) (hu : ¬ u ≤ 1 / 2) (hu1 : u ≤ 1) : rayFun s t ≠ rayFun s u := by
  intro e
  have hu' := not_le.1 hu
  unfold rayFun at e
  rw [ite_eq_left h, ite_eq_right hu] at e
  by_cases h1 : u = 1
  · subst h1
    have e2 : exchange (pt ((-s.sign * (2 - 2 * 1) : ℝ) : ℂ)) = pole := by
      norm_num
      exact N17_2Ends.exchange_pt_zero
    rw [e2] at e
    exact OnePoint.coe_ne_infty _ e
  · have hp : 0 < 2 - 2 * u := by linarith [lt_of_le_of_ne hu1 h1]
    have hz : ((-s.sign * (2 - 2 * u) : ℝ) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.2 (mul_ne_zero ?_ hp.ne')
      cases s <;> norm_num [Side.sign]
    rw [N33_1Fin.exchange_pt hz, ← Complex.ofReal_inv, ← Complex.ofReal_neg] at e
    have e1 := Complex.ofReal_injective (OnePoint.coe_injective e)
    have e2 := congrArg abs e1
    rw [sign_abs, abs_neg, abs_inv, neg_mul, abs_neg, sign_abs, abs_of_pos hp, abs_of_nonneg (by linarith [ht.1])] at e2
    have : 1 < (2 - 2 * u)⁻¹ := one_lt_inv₀ hp |>.2 (by linarith)
    linarith

theorem exch_inj {p q : Sph} (h : exchange p = exchange q) : p = q := by
  rw [← N3_2.exchange_exchange p, h, N3_2.exchange_exchange]

theorem rayFun_inj (s : Side) : InjOn (rayFun s) unitInterval := by
  intro t ht u hu e
  have hs : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
  by_cases h : t ≤ 1 / 2 <;> by_cases h' : u ≤ 1 / 2
  · unfold rayFun at e
    rw [ite_eq_left h, ite_eq_left h'] at e
    have := mul_left_cancel₀ hs (Complex.ofReal_injective (OnePoint.coe_injective e))
    linarith
  · exact absurd e (mixed s ht h h' hu.2)
  · exact absurd e.symm (mixed s hu h' h ht.2)
  · unfold rayFun at e
    rw [ite_eq_right h, ite_eq_right h'] at e
    have := mul_left_cancel₀ (neg_ne_zero.2 hs) (Complex.ofReal_injective (OnePoint.coe_injective (exch_inj e)))
    linarith

/-- **The wall rays are simple half chords.** -/
theorem rayC_half (s : Side) : halfChord (rayC s) ∧ (rayC s).Simple := by
  refine ⟨⟨?_, ?_, (rayC_sub_closure s).trans (closure_minimal ?_ isClosed_closure)⟩, N11_3Fin.simple_ofFun (continuous_rayFun s).continuousOn (rayFun_inj s)⟩
  · unfold rayC
    rw [N4_3Rep.start_ofFun (continuous_rayFun s).continuousOn]
    unfold rayFun
    norm_num
  · have : rayFun s 1 = pole := by
      unfold rayFun
      norm_num
      exact N17_2Ends.exchange_pt_zero
    rw [← this]
    exact N27_5.finish_ofFun' (continuous_rayFun s).continuousOn
  · exact N14_4FinPr.ray_sub s

end IGBlueprint.Lib.N11_4Jns
