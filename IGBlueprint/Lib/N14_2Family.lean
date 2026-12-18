import IGBlueprint.Lib.N14_2Restart
import IGBlueprint.Lib.N14_2Chord
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N15_3Mirror

/-! Both orientations of the marked family, without assuming reversibility
for the restart and scaling assertions. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N1_1 N1_3

theorem chart_one {k : ℝ} (hk : 0 < k) (s : Side) (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    inChart s.toRight (chordal k (.one s (s.sign*x) r)) = chordal k (.one .right x r) := by
  cases s
  · have he : chordal k (.one .left (Side.left.sign*x) r) =
        inChart Side.left.toRight (chordal k (.one .right x r)) := by
      rw [toRight_left,inChart_mirror,← N15_3.chordal_swap hk (ordered_right hx r)]
      change chordal k (.one .left (-1*x) r) = chordal k (.one .left (-x) r)
      rw [neg_one_mul]
    rw [he,inChart_toRight_invol]
  · rw [toRight_right,inChart_id,show Side.right.sign * x = x from one_mul x]

theorem marked_one {k r : ℝ} (hk : ordinary k) (hr : -2 < r) (s : Side) :
    MarkedFamily s (fun x => chordal k (.one s (s.sign*x) r)) := by
  intro x hx
  dsimp only
  constructor
  · intro a ha
    rw [chart_one hk.1 s r hx,chart_one hk.1 s r (mul_nonneg ha.le hx)]
    exact (N61_1.chordal_wdil' hk.1 (ordered_right hx r) ha).symm
  · rw [chart_one hk.1 s r hx]
    have h := restart_one hx hk hr
    refine ⟨h.1,h.2.1,fun S hS => ?_⟩
    have hc := h.2.2 S hS
    have he : (fun c f ν => ∃ v, CarriesMark f c x v ∧
        ν = inChart s.toRight (chordal k (.one s (s.sign*v) r))) =
        (fun c f ν => ∃ v, CarriesMark f c x v ∧ ν = chordal k (.one .right v r)) := by
      funext c f ν
      apply propext
      exact exists_congr fun v => and_congr_right fun hv => by rw [chart_one hk.1 s r hv.1]
    rw [he]
    exact hc

theorem marked_reversal {k r : ℝ} (hk : ordinary k) (s : Side) (hr : -2 < r)
    (ha : AdjacentReversal k (s.select 0 r) (s.select r 0)) :
    ∃ F, MarkedFamily s.opp F ∧ F 0 = reverseLaw (chordal k (.one s 0 r)) ∧
      ∀ x, 0 ≤ x → F x = chordal k (.one s.opp (s.opp.sign*x) r) := by
  refine ⟨_,marked_one hk hr s.opp,?_,fun _ _ => rfl⟩
  rw [mul_zero,reverse_seed hk.1 s ha]

end IGBlueprint.Lib.N14_2
