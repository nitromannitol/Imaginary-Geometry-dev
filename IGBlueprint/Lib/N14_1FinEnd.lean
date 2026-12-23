import IGBlueprint.Lib.N14_1FinTrcChnLft
import IGBlueprint.Lib.N14_1FinTrcChnArcRgt
import IGBlueprint.Lib.N14_1FinTop

/-!
# Node 14.1: the uniqueness, and the node from the existence at `k = 4`

`uniq`: for `ordinary k` and a legal word, two laws on pairs of curves with the prescribed conditional laws are equal. No open input.
`n14_1_of_four`: the text of `n14_1` from the existence at `k = 4` alone; for `k ≠ 4` the existence is proved in `N14_1FinTop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N14_1FinEnd
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc

/-- The chain of cuts on both sides. -/
theorem chain : ∀ s, ChainS s
  | .left => chainS_left
  | .right => chainS_right

/-- **The uniqueness in 14.1.** -/
theorem uniq {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.legal) : N14_1FinTst.Uniq k w :=
  N14_1FinTop.uniq_of_chain hk hw chain

/-- **14.1 from the existence at `k = 4`.** -/
theorem n14_1_of_four
    (h4 : ∀ w : Word, w.legal → ∃ ν, Bichord 4 w ν ∧ ν.map Prod.fst = chordal 4 (w.more 0 2) ∧ ν.map Prod.snd = chordal 4 (w.more 2 0))
    (k : ℝ) (hk : ordinary k) (w : Word) (hw : w.legal)
    (U : Region) (a b : Sph) (f : SphereMap) (hf : StripChart f U a b) :
    (∃! μ, BichordIn f k w μ) ∧
    ∀ μ, BichordIn f k w μ →
      μ.map Prod.fst = chordIn f k (w.more 0 2) ∧
      μ.map Prod.snd = chordIn f k (w.more 2 0) :=
  N14_1FinTop.n14_1_of_chain chain h4 k hk w hw U a b f hf

end IGBlueprint.Lib.N14_1FinEnd
