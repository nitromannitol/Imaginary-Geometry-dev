import IGBlueprint.Lib.N79_1FedRchPts
import IGBlueprint.Lib.N27_6FinRte
import IGBlueprint.Lib.N63_3FinCov
import IGBlueprint.Lib.N62_6FinNac
import IGBlueprint.Lib.N79_1CovScl

/-!
# `FieldStep` of node 79.1: the constant data

`out_law`: the field of the outgoing word of 27.6, moved by a constant, is the field `corner` with the height of the ray on one side and the data `w` on
the other side.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedFil

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_6Fin
open IGBlueprint.Lib.N79_1FedRch (corner)

/-- The gap at the landing, on the side of the arc. -/
def dgap (k : ℝ) (e : Side) (w : ℝ) : ℝ := e.select (0 : ℝ) 1 * period k + e.opp.select (-lam k) (lam k - period k) - w

theorem out_law {k : ℝ} (hk : 0 < k) (e : Side) (w : ℝ) :
    ((outW k e.opp (dgap k e w)).field k).map (fun g => shift g (-(e.opp.sign * lam k - dgap k e w - w))) = (corner k e w).law := by
  have hv := N7_1H.stepsOf_valid k (outW k e.opp (dgap k e w))
  rw [← N43_2Fin.law_stepsOf, N63_3Fin.law_shift hv]
  refine N62_6Fin.law_congr (fun y hy => (hv y hy).mono fun _ h => congrArg (· + _) h) (N79_1Cov.fla_valid _ _ _) (S := {0}) (finite_singleton _) fun x hx => ?_
  obtain ⟨h1, h2⟩ := outW_heights hk e.opp (dgap k e w)
  have hee : e.opp.opp = e := by cases e <;> rfl
  rw [hee] at h2
  show (outW k e.opp (dgap k e w)).heights k x + _ = if x ∈ e.ray then w else e.sign * (period k - lam k)
  rcases ray_or e hx with h | h
  · rw [h2 x h, ite_eq_left h]; ring
  · have hn : x ∉ e.ray := fun h' => by
      have a1 : 0 < e.opp.sign * x := h
      have a2 : 0 < e.sign * x := h'
      cases e <;> simp only [Side.sign, Side.opp] at a1 a2 <;> linarith
    rw [h1 x h, ite_eq_right hn]
    unfold dgap
    cases e
    · show _ + -(_ - (0 * period k + (lam k - period k) - w) - w) = -1 * (period k - lam k)
      ring
    · show _ + -(_ - (1 * period k + -lam k - w) - w) = 1 * (period k - lam k)
      ring

end IGBlueprint.Lib.N79_1FedFil
