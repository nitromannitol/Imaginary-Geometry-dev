import IGBlueprint.Lib.N6_3CoverAll

/-!
# Node 6.3: the joint end germ, with its declared inputs as exact premises

IG.tex 2360-2413. The frozen conclusion of `n6_3`, from

* `hC`: the completed-pocket field law (advisor answer Q010, the universal proposition of the
  lead's `IGBlueprint.Lib.N4_5Completed.conditional_completed_pocket`);
* `h61`: the first clause of frozen `n6_1` (interval comparison of stopped laws);
* `h32`: frozen `n3_2` (adjacent reversal), through its first clause.

Everything else is proved here: the countable cover by merger couplings
(`N6_3CoverAll.cover_couplings`) and the reduction `N6_3MergeAC.n6_3_of_couplingsAC`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace IGBlueprint.Lib.N6_3Root
open IGBlueprint IGBlueprint.Lib

/-- **Node 6.3 from the completed-pocket law, n6_1 and n3_2.** -/
theorem n6_3_of_completed (hC : N6_3PocketRecords.CompletedPocketLaw)
    (h61 : ∀ q : ℝ, 0 < q → ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped q w) (L.stopped q v))
    (h32 : ∀ k a b : ℝ, flowing k → -2 < a → -2 < b → AdjacentReversal k a b)
    (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  N6_3MergeAC.n6_3_of_couplingsAC k w hk hw
    (N6_3CoverAll.cover_couplings hC hk (N6_3Corridor.launch41 k hk) (h61 k hk.1)
      (fun w' hw' => (h32 k _ _ hk (N6_3.total_gt hw' .left) (N6_3.total_gt hw' .right)).1))

end IGBlueprint.Lib.N6_3Root
