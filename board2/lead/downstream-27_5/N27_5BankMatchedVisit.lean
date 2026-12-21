import IGBlueprint.Lib.N27_5MatchedHeight
import IGBlueprint.Lib.N27_5LocalMatch

/-! The real bank comparison can identify the height on a single
pair of actual matched physical positions. On each sufficiently
short simple interval this supplies the full local marked
correspondence, including the desired original interior visit. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N27_5BankMatchedVisit
open N27_5MatchedHeight N27_5PieceClock N27_5LocalMatch

/-- Neither the calibration pair nor the designated visit needs to
use a common capacity parameter. The actual compact-piece clock maps
each matched point to its unique time in the other simple piece. -/
theorem localMatch_of_calibrated_pair {a b : Passage} {k s u t v : ℝ}
    (hsu : s<u) (htv : t<v)
    (haI : Icc s u⊆a.I) (hbI : Icc t v⊆b.I)
    (ha : ContinuousOn a.pos (Icc s u)) (hb : ContinuousOn b.pos (Icc t v))
    (hai : InjOn a.pos (Icc s u)) (hbi : InjOn b.pos (Icc t v))
    (hPiece : a.piece s u=b.piece t v)
    (haLift : liftedSecants (Icc s u) a.pos a.arg)
    (hbLift : liftedSecants (Icc t v) b.pos b.arg)
    {x y x' y' : ℝ} (hx : x∈Icc s u) (hy : y∈Icc s u) (hxy : x<y)
    (hx' : x'∈Icc t v) (hy' : y'∈Icc t v)
    (hX : a.pos x=b.pos x') (hY : a.pos y=b.pos y')
    (hAnchor : a.offset+chi k*a.arg x y=b.offset+chi k*b.arg x' y')
    {r w : ℝ} (hr : r∈Ioo s u) (hw : w∈Ioo t v) (hrw : a.pos r=b.pos w) :
    localMatch a b k r w := by
  obtain ⟨R,hRc,hRm,hMap,hRt,hRv,hPos⟩ := exists_piece_clock hsu htv ha hb hai hbi hPiece
  have hRx : R x=x' := hbi (hMap hx) hx' ((hPos x hx).symm.trans hX)
  have hRy : R y=y' := hbi (hMap hy) hy' ((hPos y hy).symm.trans hY)
  have hM := agreesOn_of_one_pair hPiece hbi haLift hbLift hRc hRm hMap hPos hx hy hxy
    (by rwa [hRx,hRy])
  obtain ⟨q,hq,hLocal⟩ := localMatch_of_agreesOn hsu htv haI hbI ha hb hai hbi hM hr
  obtain ⟨I,hI,hIa,S,hSr,hMapS,hSm,hSc,hPosS,hArgS⟩ := hLocal
  have hqr : a.pos r=b.pos q := by
    have h := hPosS r (mem_of_mem_nhds hI)
    rwa [hSr] at h
  have hqw : q=w := hbi (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self hw) (hqr.symm.trans hrw)
  exact ⟨I,hI,hIa,S,hSr.trans hqw,hMapS,hSm,hSc,hPosS,hArgS⟩

end IGBlueprint.Lib.N27_5BankMatchedVisit

#print axioms IGBlueprint.Lib.N27_5BankMatchedVisit.localMatch_of_calibrated_pair
