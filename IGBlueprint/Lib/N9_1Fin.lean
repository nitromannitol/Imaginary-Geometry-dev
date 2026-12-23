import IGBlueprint.Lib.N9_1FinFour
import IGBlueprint.Lib.N9_1FinWord

/-!
# Node 9.1: the two ends of the reference chord

IG.tex 3525-3542. The reference word of a valid profile is legal (`legal_reference`). For
`k < 4` the joint end germ of its chord is trivial by node 6.3, taken here as a hypothesis with its
exact frozen statement. At `k = 4` it is `ends_four`, which needs no open input: the terminal germ
comes from the reversal of level lines. Nodes 7.1 and 7.2 are not used.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N9_1Fin

open IGBlueprint

/-- **Node 9.1 from node 6.3.** -/
theorem n9_1_of
    (h63 : ∀ (k : ℝ) (w : Word), flowing k → w.legal →
      EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w))
    (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) :
    EndTrivial (p.reference k) := by
  have hw := legal_reference hk.1 hp
  rcases hk.2.lt_or_eq with h | rfl
  · exact (h63 k _ ⟨hk.1, h⟩ hw).1
  · exact (ends_four _ hw).1

end IGBlueprint.Lib.N9_1Fin
