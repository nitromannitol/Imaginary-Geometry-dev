import IGBlueprint.S07
import IGBlueprint.Lib.N7_2FinPR

/-!
# Node 7.2 from node 6.5

The only open input is the reversal theorem 6.5 for legal words with at most one separated mark on
each shore, for `0 < κ < 4`. At `κ = 4` the same statement is the second part of node 7.1
(sealed).

The proof: the chordal law of a word against another one with the same marks, the same first and the
same last partial sum has, on the event that the changed shores are avoided, a density which is a
product of powers of side derivatives, side ratios and inverse chart values (`dens`).
* Nonnegative end values: the density of the actual word against the protected word is
  `Profile.density` up to a constant (`part_ends`).
* Reversal: compare the protected word with the word with one jump on each shore, reverse the latter,
  and compare again on the exchanged side (`part_rev`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 7.2 from node 6.5.** -/
theorem n7_2_of
    (h6_5 : ∀ (k : ℝ) (w : Word), flowing k → w.legal → w.atMostOne → ReversalByPowers k w)
    (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) :
    IsProbabilityMeasure (p.reference k) ∧
    (∀ᵐ c ∂p.reference k, p.isMiddle c ∧ 0 < p.density k c) ∧
    0 < p.weighted k univ ∧ proportional (reverseLaw (p.weighted k)) (p.turned.weighted k) ∧
    (p.endsOK → p.weighted k univ < ⊤ ∧ 0 < p.mass k ∧
      proportional (p.weighted k) (p.restricted k)) := by
  have hrev : ∀ w : Word, w.legal → w.atMostOne → ReversalByPowers k w := fun w hw h1 => by
    rcases hk.2.lt_or_eq with h | h
    · exact h6_5 k w ⟨hk.1, h⟩ hw h1
    · subst h; exact (IGBlueprint.n7_1.2.1 w hw h1).1
  refine ⟨?_, part_mid hk hp, part_pos hk hp, part_rev hk hp hrev, part_ends hk hp⟩
  rw [ref_eq hp]
  exact StageLaw.isProbabilityMeasure_chordal hk.1 (Shp.ordered _ _)

end IGBlueprint.Lib.N7_2Fin
