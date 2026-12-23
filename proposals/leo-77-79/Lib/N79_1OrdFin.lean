import IGBlueprint.Lib.N79_1OrdApt
import IGBlueprint.Lib.N79_1RulAptTop

/-!
# Node 79.1: the order of the two lines, on the event that one of them lands in its receiver

The exact text of `OrderedLines` fails for some good cuts, see `N79_1OrdApt`. Two repairs:

* `orderedApart : OrderedApart`: the landing points differ modulo turns. No open part is used. By `orderedLines_iff` (`N79_1OrdNot`) nothing less is enough.
* `orderedReceived_of ... : OrderedReceived`: one of the two lines lands in its receiver. This uses `ApartStep`.

A crossing pair lands in both receivers, so `crossing_of_received` gives `I.crossing` from the second one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Ord

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RulOrd

theorem orderedApart : OrderedApart := ordered_apart_of N79_1.meetStep N79_1.baseStep N79_1RulMrk.markStep

/-- The repaired text: at least one of the two lines lands in its own receiver. -/
def OrderedReceived (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ A B : Curve, I.graphAt p h false A → I.graphAt p h true B →
    (A.finish ∈ I.receive false ∨ B.finish ∈ I.receive true) → I.ordered (A, B)

/-- **The repaired text from `ApartStep`.** -/
theorem orderedReceived_of_apart (hA : ApartStep) (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : OrderedReceived p := by
  rintro I ⟨hI, hs, hm⟩
  have hE : AEMeasurable (I.experiment p) (I.gaussian p) := (hL I hI hs).1.1
  have hnull : ∀ second : Bool, NullMeasurableSet {h | (N79_1Rul.held second (I.experiment p h)).finish ∈ I.receive (!second)} (I.gaussian p) :=
    fun second => ((N79_1Rul.measurable_held second).comp_aemeasurable hE).nullMeasurableSet_preimage
      (N1_1.measurable_finish (N79_1Rul.receiveStep I hI (!second)))
  have h1 := (ae_restrict_iff'₀ (hnull true)).1 (hA p hp hL I hI hs hm true)
  have h2 := (ae_restrict_iff'₀ (hnull false)).1 (hA p hp hL I hI hs hm false)
  filter_upwards [h1, h2, (hL I hI hs).1.2, (hL I hI hs).2.2.2.2.1, orderedApart p hp hL I hI hs] with h h1 h2 h3 h4 h5 A B gA gB hR
  have eA : (I.experiment p h).1 = A := by
    rcases h3.1 with h6 | ⟨-, h6⟩
    · exact h4 _ _ _ h6 gA
    · exact absurd gA (h6 A)
  have eB : (I.experiment p h).2 = B := by
    rcases h3.2 with h6 | ⟨-, h6⟩
    · exact h4 _ _ _ h6 gB
    · exact absurd gB (h6 B)
  refine h5 A B gA gB fun j e => ?_
  rcases hR with hR | hR
  · have h7 : value B.finish = deck (-j) (value A.finish) := by
      rw [e, deck_deck, add_neg_cancel, deck_zero]
    refine h1 (show (I.experiment p h).1.finish ∈ I.receive false by rw [eA]; exact hR)
      (show (I.experiment p h).2.finish ∈ I.oneEdge by rw [eB]; exact gB.2.2.1) (-j) ?_
    show value (I.experiment p h).2.finish = deck (-j) (value (I.experiment p h).1.finish)
    rw [eA, eB]; exact h7
  · refine h2 (show (I.experiment p h).2.finish ∈ I.receive true by rw [eB]; exact hR)
      (show (I.experiment p h).1.finish ∈ I.oneEdge by rw [eA]; exact gA.2.2.1) j ?_
    show value (I.experiment p h).1.finish = deck j (value (I.experiment p h).2.finish)
    rw [eA, eB]; exact e

/-- The repaired text from the open parts of `ApartStep`. -/
theorem orderedReceived_of (hLa : N79_1Rul.LawStep) (hLe : N79_1Rul.LevelStep) (hMo : N79_1Rul.MoveStep) (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : OrderedReceived p :=
  orderedReceived_of_apart (N79_1RulApt.apartStep_of hLa hLe hMo) p hp hL

/-- Two lines which land in their receivers cross. -/
theorem crossing_of_received {p : PairParameters} (h : OrderedReceived p) {I : AnnularCut} (hI : Good p I) :
    ∀ᵐ h ∂I.gaussian p, ∀ A B : Curve, I.graphAt p h false A → I.graphAt p h true B →
      A.finish ∈ I.receive false → B.finish ∈ I.receive true → I.crossing (A, B) :=
  (h I hI).mono fun _ h A B gA gB h1 h2 => ⟨h A B gA gB (Or.inl h1), h1, h2⟩

end IGBlueprint.Lib.N79_1Ord
