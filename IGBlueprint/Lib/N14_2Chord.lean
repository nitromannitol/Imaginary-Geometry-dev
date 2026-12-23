import IGBlueprint.Lib.N16_2
import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.S03Data

/-! Zero seed weights do not affect the stage law. Consequently the
physical reversal and the exchanged one-sided law follow from the
corresponding adjacent statements, for any positive parameter. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N3_2

theorem zero_pair {k : ℝ} (hk : 0 < k) : adjLaw k 0 0 = chordal k .bare := by
  have ho : Word.bare.ordered := by
    rw [N7_1K.ordered_iff]
    simp [Word.bare]
  apply N14_1.chordal_eq_of_cum hk (ordered_adj _ _) ho
  intro s r hr
  rw [cum_adjacent_side _ _ _ hr]
  cases s <;> symm <;> exact Finset.sum_eq_zero fun i _ => Fin.elim0 i

theorem bare_reversal {k : ℝ} (hk : 0 < k) (ha : AdjacentReversal k 0 0)
    {U : Region} {x y : Sph} {f : SphereMap} (hf : ChordChart f U x y) :
    backwards (chordIn f k .bare) = chordIn (f ∘ exchange) k .bare := by
  unfold chordIn
  rw [← zero_pair hk]
  exact ha.2.1 U x y f hf

theorem one_pair {k : ℝ} (hk : 0 < k) (s : Side) (r : ℝ) :
    adjLaw k (s.select r 0) (s.select 0 r) = chordal k (.one s 0 r) := by
  have ho : (Word.one s 0 r).ordered := by
    rw [N7_1K.ordered_iff]
    cases s <;> simp [Word.one,Side.select]
  apply N14_1.chordal_eq_of_cum hk (ordered_adj _ _) ho
  intro t x hx
  rw [cum_adjacent_side _ _ _ hx]
  symm
  cases t <;> cases s
  · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ x then r else 0) = r
    simp [hx]
  · exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  · exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  · show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ x then r else 0) = r
    simp [hx]

theorem reverse_seed {k r : ℝ} (hk : 0 < k) (s : Side)
    (ha : AdjacentReversal k (s.select 0 r) (s.select r 0)) :
    reverseLaw (chordal k (.one s 0 r)) = chordal k (.one s.opp 0 r) := by
  rw [← one_pair hk s,← one_pair hk s.opp,← N16_2.antiExchange_eq hk]
  cases s <;> exact ha.2.2

end IGBlueprint.Lib.N14_2
