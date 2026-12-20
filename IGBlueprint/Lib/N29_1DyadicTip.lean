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

/-- Transport of two selected sheets through a capacity shift is equivalent to matching
their real driver values at the new cut. -/
theorem selected_tipLog_viewedAt_iff {e : PlaneRay} (he : e.generated) (c : ℝ) (i j : ℤ) :
    (∀ s, deck j ((e.viewedAt c).tipLog s) = deck i (e.tipLog (s + c)) - (c : ℂ)) ↔
      fracTurn (e.U c) + (j : ℝ) * fullTurn = e.U c + (i : ℝ) * fullTurn := by
  obtain ⟨k, hk, htip⟩ := tipLog_viewedAt he c
  have hlog (s : ℝ) :
      deck j ((e.viewedAt c).tipLog s) = deck (k + j) (e.tipLog (s + c) - (c : ℂ)) := by
    rw [htip, deck_deck]
  have hr (s : ℝ) : deck i (e.tipLog (s + c)) - (c : ℂ) =
      deck i (e.tipLog (s + c) - (c : ℂ)) := by
    unfold deck
    ring
  have hTurn : 0 < fullTurn := by unfold fullTurn; positivity
  constructor
  · intro h
    have h0 := h 0
    rw [hlog, hr] at h0
    have hn := congrArg Complex.im h0
    simp [deck, Complex.mul_im] at hn
    have hi : (k : ℝ) + (j : ℝ) = (i : ℝ) := hn.resolve_right hTurn.ne'
    rw [hk, add_assoc, ← add_mul, hi]
  · intro h s
    have hki : ((k + j : ℤ) : ℝ) * fullTurn = (i : ℝ) * fullTurn := by
      rw [hk, add_assoc, ← add_mul] at h
      push_cast
      exact add_left_cancel h
    have hin : k + j = i := by exact_mod_cast mul_right_cancel₀ hTurn.ne' hki
    rw [hlog, hr, hin]

end IGBlueprint.Lib.N29_1
