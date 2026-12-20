import IGBlueprint.Lib.N29_1RelativeTransport

set_option autoImplicit false
noncomputable section

open Set Filter Topology
namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- The selected ray at the new capacity origin is the old selected ray with a fixed
translation and the capacity-time shift, including the signed deck adjustment. -/
theorem selected_pointwise_viewedAt {e : PlaneRay} (he : e.generated) (c : ℝ) (i j : ℤ) :
    let d := fracTurn (e.U c) + (j : ℝ)*fullTurn - (e.U c + (i : ℝ)*fullTurn)
    ∀ t, deck j ((e.viewedAt c).tipLog t) =
      deck i (e.tipLog (t+c)) + (-(c : ℂ) + (d : ℂ)*Complex.I) := by
  intro d
  obtain ⟨k,hk,htip⟩ := tipLog_viewedAt he c
  have hd : d = ((k+j-i : ℤ) : ℝ)*fullTurn := by
    dsimp only [d]; rw [hk]; push_cast; ring
  intro t
  rw [htip,deck_deck,hd]
  simp only [deck,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_intCast,Int.cast_sub,Int.cast_add]
  push_cast
  ring

/-- Equality of the real selected-driver discrepancies gives a common pointwise
translation at corresponding times for both rays. -/
theorem common_selected_pointwise_transport {e f : PlaneRay} (he : e.generated) (hf : f.generated)
    (c : ℝ) (i j i' j' : ℤ)
    (hd : fracTurn (e.U c) + (i' : ℝ)*fullTurn - (e.U c + (i : ℝ)*fullTurn) =
      fracTurn (f.U c) + (j' : ℝ)*fullTurn - (f.U c + (j : ℝ)*fullTurn)) :
    ∃ w : ℂ, w.re = -c ∧
      (∀ t, deck i' ((e.viewedAt c).tipLog t) = deck i (e.tipLog (t+c)) + w) ∧
      (∀ t, deck j' ((f.viewedAt c).tipLog t) = deck j (f.tipLog (t+c)) + w) := by
  let d := fracTurn (f.U c) + (j' : ℝ)*fullTurn - (f.U c + (j : ℝ)*fullTurn)
  refine ⟨-(c : ℂ) + (d : ℂ)*Complex.I,by simp,?_,selected_pointwise_viewedAt hf c j j'⟩
  have h := selected_pointwise_viewedAt he c i i'
  dsimp only at h
  rw [hd] at h
  exact h

end IGBlueprint.Lib.N29_1
