import IGBlueprint.Lib.N6_5FinAll

/-!
# Node 6.5, "Reversal with one separated point per side"

**`n6_5_of`**: the frozen statement `IGBlueprint.n6_5` from

* `h63`, `h64`: the frozen statements of nodes 6.3 and 6.4,
* `h32`: the frozen statement of node 3.2,
* `hYu`: the exact statement of `External.Yu.prop_2_1` (the two orders of a pair of flow lines),
* `hOne`: the exact statement of `External.Yu.one_sided_reversal` (one-sided reversal).

The prose proof (IG.tex 2515-2670) uses all five. Node 4.1 enters only through 6.3 and 6.4.

Outline.
1. One mark at unit distance, constant cumulative `b < 0` on the other side (`N6_5FinFirst`):
   reverse the pair with the words `(-(b+2); r + b + 2)` and `(0; r)`. The second curve reverses by
   the one-sided theorem, the first one beside it by 3.2, and the result is a weighted pair of the
   same kind; condition on the first curve and read the pocket at the mark.
2. Beside a typical holder, reversal of all component laws (`N6_5FinFlips`, `N6_5FinTurn`).
3. The comparison of two pairs (`core_of` in `N6_5FinCore`), where 6.3 and 6.4 are used.
4. Reduction of the remaining positions of the cumulatives to one case by the mirror and by the
   exchange of the ends (`N6_5FinRev`, `N6_5FinAll`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 6.5** from the frozen statements of 6.3, 6.4 and 3.2 and the two cited theorems of
Yu's paper, all taken with their exact types. -/
theorem n6_5_of
    (h63 : ∀ (k : ℝ) (w : Word) (_ : flowing k) (_ : w.legal),
      EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w))
    (h64 : ∀ (k : ℝ) (s : Side) (w : Word) (b : ℝ) (_ : flowing k) (_ : w.ordered)
      (_ : ∀ r, 0 ≤ r → -2 < w.cum s r) (_ : -2 < b) (c d : Curve) (_ : Holder c s w)
      (_ : Holder d s w) (_ : SameEndsOff s c d),
      HolderLaw k w s b c (holderDraw k w s b c) ∧ HolderLaw k w s b d (holderDraw k w s b d) ∧
        CommonPart (holderDraw k w s b c) (holderDraw k w s b d))
    (h32 : ∀ (k a b : ℝ) (_ : flowing k) (_ : -2 < a) (_ : -2 < b), AdjacentReversal k a b)
    (hYu : ∀ (k ρ : ℝ) (_ : flowing k) (w : Word) (_ : w.ordered)
      (_ : w.left.Pairwise (fun a b => b.1 < a.1)) (_ : w.right.Pairwise (fun a b => a.1 < b.1))
      (αL αR : ℝ → ℝ) (_ : -2 < ρ) (_ : ∀ s r, 0 ≤ r → -2 < w.cum s r)
      (_ : ∀ s r, 0 ≤ r → -2 < (YuWays.tildeWord w ρ).cum s r)
      (A B : Set Curve) (_ : MeasurableSet A) (_ : MeasurableSet B),
      YuWays.firstWay k ρ w αL αR A B = YuWays.thirdWay k ρ w αL αR A B ∧
        YuWays.secondWay k ρ w αL αR A B = YuWays.thirdWay k ρ w αL αR A B)
    (hOne : ∀ (k : ℝ) (_ : 0 < k) (_ : k ≤ 4) (r : Marks) (_ : ∀ m ∈ r, 0 ≤ m.1)
      (_ : r.Pairwise (fun a b => a.1 < b.1))
      (_ : ∀ s : ℝ, 0 ≤ s → -2 < (⟨[], r⟩ : Word).cum .right s),
      IsTilt (reverseLaw (chordal k ⟨[], r⟩))
        (chordal k ⟨(⟨[], r⟩ : Word).checkSide .right, []⟩) (sideTilt k r))
    (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) (h : w.atMostOne) :
    ReversalByPowers k w :=
  reversal_of_rev hk hw (rev_all h63 h64 h32 (N5_3Fin.pair_of_yu hYu) hOne hk hw h)

end IGBlueprint.Lib.N6_5Fin
