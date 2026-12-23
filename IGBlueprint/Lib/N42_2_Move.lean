import IGBlueprint.Lib.N35_3PoleField
import IGBlueprint.Lib.N35_3Sums
import IGBlueprint.Lib.N17_2Far

/-! Node 42.2, the moved word: the field law in the base coordinates. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib

/-- The word seen from the target `e`, in the identity frame. -/
def Base422 (K : ℝ) (w : Word) (e : Sph) :=
  if e = pole then w else w.retarget K (value e).re

/-- Retargeting a branching word at a nonzero real point gives a legal word. -/
theorem legal_retarget422 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K) (r : ℝ)
    (hr : r ≠ 0) : (w.retarget K r).legal := by
  unfold Word.retarget
  split_ifs with h
  · exact N35_3.positive_legal hK hw h
  · exact N35_3.legal_swap (N35_3.positive_legal hK (N35_3.branching_swap hw)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hr)))

/-- First step of the move: the field of `w`, seen from `e`, has the law of the base word. -/
theorem move422_base (K : ℝ) (w : Word) (e : Sph) (x : ℝ) (hK : 4 < K)
    (he : e ∈ frontier half) (hne : e ≠ pt 0) (hr : e ≠ pole ∨ x ≠ 0 → w.branching K) :
    HasLawOn (w.field K) (fun h => if e = pole then h else targetField K (value e).re h)
      ((Base422 K w e).field K) := by
  by_cases hp : e = pole
  · have e1 : (fun h : HField => if e = pole then h else targetField K (value e).re h) = id := by
      funext h
      rw [if_pos hp]
      rfl
    rw [e1, show Base422 K w e = w from if_pos hp]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  · have hb : w.branching K := hr (Or.inl hp)
    obtain h | ⟨r, rfl⟩ := N17_2Far.frontier_half_cases he
    · exact absurd h hp
    have hv : (value (pt (r : ℂ))).re = r := rfl
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hne (by norm_num)
    have e1 : (fun h : HField => if pt (r : ℂ) = pole then h
        else targetField K (value (pt (r : ℂ))).re h) = targetField K r := by
      funext h
      rw [if_neg hp, hv]
    rw [e1, show Base422 K w (pt (r : ℂ)) = w.retarget K r from (if_neg hp).trans (by rw [hv])]
    exact N35_3.poleField35 K w hK hb r hr0 (legal_retarget422 K w hK hb r hr0)

end IGBlueprint.Lib.N42_2
