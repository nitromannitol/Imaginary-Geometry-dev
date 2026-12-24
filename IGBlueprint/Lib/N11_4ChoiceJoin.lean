import IGBlueprint.Lib.N11_4TrimChoicePath
import IGBlueprint.Lib.N11_4TrimChoiceMeas
import IGBlueprint.Lib.N11_4TrimEnds
import IGBlueprint.Lib.N11_4TrimChart
import IGBlueprint.Lib.N11_4TrimRoomFirst
import IGBlueprint.Lib.N11_4TrimRoomMeas
import IGBlueprint.Lib.N11_4TrimRoomFlanks

/-! # Node 11.4: the choice step for `.redraw`, from the parts which are still open

Every premise of `trimAltChoice_redraw_of` is a statement which has no proof yet; everything else is put in.
When a part closes, its premise is replaced by the theorem.

Open, with the lane which has it:
* seven clauses of `Choice.Room` on the trimmed records: `boxOff`, `baseFlank`, `baseBox`, `baseNear`,
  `meetsBox` (igx-w2), `flankNeg` (igx-s1), `flankOffRay` (man-w7); and `atOther` (igx-s4);
* for the path: `SideOrder` (igc-c3), `TailsOffWall` (man-w5), `OffB` (igx-s2), `Finish` (igc-c1) and
  `PastHalf` (follows from group L's field `path_half`).

Sources of the modules below this one which are not in team/c6 d3ac0efadb01 as they are used here:
team/c1 4f0e56dafccb (`N11_4TrimChoice` + Sel, Arc, Key, Fields, Poly, Conn, OffA, Path, Far), team/x2 2c0da371d461
(`ChoiceMeas`), team/s3 de7b52c6d0e0 (`ChoiceGeom`, `GeomParts`, `Orient`, `Chart`), team/res-w12 334b3f530eda
(`Ends`, `Bridge`, `CutOrder`, `RoomFirst`), team/w2 dcf270d24752 (`RoomMeas`), team/w3 5ceb19a85119 (`FarStmt`),
team/x1 23200171387a (`RegionHull`, `Region`), team/w1 e3fdac3a1487 (`proposals/w1-trimroom` `RoomFlanks`,
`proposals/w1-trimfar` `RegionFar`). -/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

noncomputable section

open MeasureTheory Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4BorelChart

open Choice

theorem trimAltChoice_redraw_of
    -- the open clauses of `Room`
    (flankNeg : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
      ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        ∀ t : Side, J₀.e.turn '' t.physicalRay = realPt '' Iio 0 → ∀ P ∈ J₀.flank .redraw t,
          (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish ∈ half →
          ∀ᶠ r in nhdsWithin (0 : ℝ) (Iio 0),
            J₀.e.turn (realPt r) ∉ closure (bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x)))
    (flankOffRay : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
      ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        ∀ t : Side, J₀.e.turn '' t.physicalRay = realPt '' Iio 0 → ∀ P ∈ J₀.flank .redraw t,
          (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish ∈ half →
          closure (bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x)) ∩
              dilation (Real.exp (midT J₀ J₁ .redraw (trim J₀ J₁ .redraw x))) ''
                (J₀.e.near (-(5 * J₀.L)) ∩ J₀.e.turn '' (realPt '' Iio 0)) ⊆
            ⋃ t', seenFlank J₀ J₁ x₀ (trim J₀ J₁ .redraw x) t')
    (boxOff : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
      ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        ∀ t, Disjoint (seenFlank J₀ J₁ x₀ (trim J₀ J₁ .redraw x) t) (seenBox J₀ J₁ (trim J₀ J₁ .redraw x)))
    (baseFlank : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
      ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        ∀ t, pt (midBasePoint J₁ .redraw) ∉ seenFlank J₀ J₁ x₀ (trim J₀ J₁ .redraw x) t)
    (baseBox : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ _ =>
      ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        pt (midBasePoint J₁ .redraw) ∉ seenBox J₀ J₁ (trim J₀ J₁ .redraw x))
    (baseNear : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ _ =>
      ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        pt (midBasePoint J₁ .redraw) ∉
          dilation (Real.exp (midT J₀ J₁ .redraw (trim J₀ J₁ .redraw x))) '' J₀.e.near (-(5 * J₀.L)))
    (meetsBox : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
      ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        (seenBox J₀ J₁ (trim J₀ J₁ .redraw x) ∩ bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x)).Nonempty)
    (atOther : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
      ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        J₁.e.turn (pt 0) ∈ closure (bare J₀ J₁ x₀ (trim J₀ J₁ .redraw x)))
    -- the open parts of the path step
    (sideOrder : SideOrder .redraw) (tailsOffWall : TailsOffWall .redraw) (offB : OffB .redraw)
    (finish : Finish .redraw) (pastHalf : PastHalf .redraw) :
    TrimAltChoiceStep .redraw := by
  have room : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
      ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        Room J₀ J₁ x₀ (trim J₀ J₁ .redraw x) := by
    intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
    have off := boxOff J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
    have meets := meetsBox J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
    exact
      { across := roomAcross J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
        flankSimple := roomFlankSimple J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
        flankOff := roomFlankOff J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
        flankWall := roomFlankWall J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
        flankNeg := flankNeg J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
        flankOffRay := flankOffRay J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
        boxOff := off
        baseFlank := baseFlank J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
        baseBox := baseBox J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
        baseNear := baseNear J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
        meetsBox := meets
        atFirst := atFirst_of sideOrder tailsOffWall offB pastHalf J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c
          x hx hs off meets
        atOther := atOther J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs }
  exact choiceStep_of_parts (measStep .redraw)
    (existsStep_of_path .redraw (pathStep_of .redraw sideOrder pastHalf tailsOffWall offB finish))
    (keyStep .redraw) (fieldsStep .redraw)
    (geomStep_redraw_of_parts (roomFactsStep_of room) endsStep chartStep)

end IGBlueprint.Lib.N11_4

#print axioms IGBlueprint.Lib.N11_4.trimAltChoice_redraw_of
