import IGBlueprint.Lib.N79_1Dkr43
import IGBlueprint.Lib.N79_1DkfFin

/-!
# Node 79.1: `Remainder` and `RemainderFull` for the first line

`remainderStep`, `remainderFull_first`: the statements `RemainderStep` and `RemainderFullStep false` of `N79_1DkfTop`, from the proof of the other group (`Line1CutRef.lean`, modules `N79_1Dkr01` to
`N79_1Dkr43`) and `refFollows`. `n79_1_of_three`: node 79.1 from the three statements which are not proved in this tree.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Dkf

open IGBlueprint IGBlueprint.CutRoute IGBlueprint.RefRoot

theorem refFollowsS (p : PairParameters) (hp : p.good) : RefFollowsS p := fun I hI hs ht x hx L hL => refFollows p I hp hI hs ht x hx L hL

/-- **`Remainder`**, from `linesGiven`. The pieces are put together as in `Cut79.remainderFull_one` of the other group. -/
theorem remainderStep : RemainderStep := by
  intro p hp hL
  have hstop : CutStop p := cutStop_of_ref_reach p hp (fun I hI hs ht => QLines.ref_ordered p I hp hI hs ht)
    (fun I hI hs ht x hx => QLines.ref_line p I hp hI hs ht x hx) (fun I hI hs => reachAll_marked I hI hs) (Piece.growthAnalytic PieceRay.rayAnalytic)
  have hj : CutJ p := cutJ_of_parts p (Cut79.cutStubMeas p hp) Cut79.capTimeMeas
    (Cut79.cutMarksMeas p hp (Piece.growthAnalytic PieceRay.rayAnalytic)) (cutWordMeas p hp)
  exact remainder_ref p hp (fun I hI hs s h => ⟨_, (hL I hI hs).2.2.2.2.2 s h⟩)
    (fun I hI hs => by filter_upwards [(hL I hI hs).2.2.2.1] with h h1 using fun A A' => h1 false A A')
    (N79_2KernelShift.kernel_shift p hp) hstop hj (CutRefJoin.cutRef p hp)
    (fun I hI hs ht => QLines.ref_ordered p I hp hI hs ht) (fun I hI hs ht x hx => QLines.ref_line p I hp hI hs ht x hx) (refFollowsS p hp)
    (fun I hI hs ht x hx => QLines.collar_equivalent p I hp hI hs ht x hx) (fun I hI hs ht x hx => QLines.ref_chart p I hp hI hs ht x hx)

/-- **`RemainderFull` for the first line**, from `linesGiven`. -/
theorem remainderFull_first : RemainderFullStep false := fun p hp hL => CutRefJoin.remainderFull_one_of_lines p hp hL (refFollowsS p hp)

/-- **Node 79.1** from the three statements which are not proved in this tree. -/
theorem n79_1_of_three (hdm : DiscMarkovStep) (hf : RemainderFullStep true) (h78 : N78_2) :
    type_of% @(n79_1_of_rest hdm remainderStep (Bool.forall_bool.2 ⟨remainderFull_first, hf⟩) h78) :=
  n79_1_of_rest hdm remainderStep (Bool.forall_bool.2 ⟨remainderFull_first, hf⟩) h78

end IGBlueprint.Lib.N79_1Dkf
