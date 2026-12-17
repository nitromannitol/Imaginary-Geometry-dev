import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N24_5Scale

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- Time shifting a generated ray changes its log tip by the inverse dilation and one
constant deck translation. The integer is determined by the driver at the new origin. -/
theorem tipLog_viewedAt {e : PlaneRay} (he : e.generated) (c : ℝ) :
    ∃ j : ℤ, fracTurn (e.U c) = e.U c + j * fullTurn ∧
      ∀ s, (e.viewedAt c).tipLog s = deck j (e.tipLog (s + c) - c) := by
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 (N24_5Scale.cis_fracTurn (e.U c))
  have hturn : fracTurn (e.U c) = e.U c + j * fullTurn := by
    have him := congrArg Complex.im hj
    simp [Complex.mul_im, fullTurn] at him ⊢
    linarith
  refine ⟨j, hturn, fun s => ?_⟩
  have hU : (e.viewedAt c).U s = e.U (s + c) + j * fullTurn := by
    show fracTurn (e.U c) + (e.U (s + c) - e.U c) = _
    rw [hturn]
    ring
  have hξ : cis (-(e.viewedAt c).U s) = cis (-e.U (s + c)) := by
    rw [hU, neg_add, ← sub_eq_add_neg, cis_sub_int_mul]
  have hB : diskB s ((e.viewedAt c).inv s) = diskB (s + c) (e.inv (s + c)) := by
    rw [N24_5Scale.inv_viewedAt c he]
    funext z
    by_cases hz : z = 0
    · simp [diskB, hz]
    · simp only [diskB, if_neg hz, localCoord, Function.comp_apply, N24_5Scale.value_dilation]
      have hscale : ((Real.exp (-s) : ℝ) : ℂ) * (Real.exp (-c) : ℝ) = Real.exp (-(s + c)) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add]
      rw [← hscale]
      ring
  rw [tipLog_eq, tipLog_eq, hξ, hB, hU]
  unfold deck
  push_cast
  ring

end IGBlueprint.Lib.N29_1
