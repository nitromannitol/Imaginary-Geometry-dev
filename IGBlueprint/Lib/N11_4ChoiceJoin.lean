import IGBlueprint.Lib.N11_4TrimChoiceFinish
import IGBlueprint.Lib.N11_4PathOff
import IGBlueprint.Lib.N11_4TrimSideOrder
import IGBlueprint.Lib.N11_4TrimFarSide
import IGBlueprint.Lib.N11_4TrimTailsOff
import IGBlueprint.Lib.N11_4TrimFlankNeg
import IGBlueprint.Lib.N11_4TrimRoomAtOther
import IGBlueprint.Lib.N11_4TrimOffRayJoin
import IGBlueprint.Lib.N11_4TrimMeets
import IGBlueprint.Lib.N11_4TrimChoicePath
import IGBlueprint.Lib.N11_4TrimChoiceMeas
import IGBlueprint.Lib.N11_4TrimEnds
import IGBlueprint.Lib.N11_4TrimChart
import IGBlueprint.Lib.N11_4TrimRoomFirst
import IGBlueprint.Lib.N11_4TrimRoomMeas
import IGBlueprint.Lib.N11_4TrimRoomFlanks

/-! # Node 11.4: the choice step for `.redraw`

`trimAltChoice_redraw` gives `TrimAltChoiceStep .redraw` from the two statements which are still open:

* `pastHalf`: the path so far stays in the closed half plane (`Choice.PastHalf .redraw`, from group L's field
  `path_half`);
* `farK`: some arc is declared for the middle box of the second end (group L's next push).

Everything else is put in.

Sources of the modules below this one which are not in team/c6 d3ac0efadb01 as they are used here:
team/c1 e5b2b41d7064 (`N11_4TrimChoice` + Sel, Arc, Key, Fields, Poly, Conn, OffA, Path, Far, Deep, Finish),
team/x2 2c0da371d461 (`ChoiceMeas`) and 0672b35c2 (`OffRay`, `OffRayJoin`), team/s3 de7b52c6d0e0 (`ChoiceGeom`,
`GeomParts`, `Orient`, `Chart`), team/res-w12 334b3f530eda (`Ends`, `Bridge`, `CutOrder`, `RoomFirst`), team/w2
dcf270d24752 (`RoomMeas`) and 065a0e18c (`Meets`), team/s2 57a84c949 (`PathJan`, `PathWays`, `PathJoin`,
`PathOff`), team/c3 bb8f6c604 (`SideOrder`), team/x1 dde03adf7 (`FarSideStmt`, `FarSide`, `TailsOff`,
`RegionHull`, `Region`), team/s1 9d6a3dbb1 (`FlankNeg`), team/s4 8d18a19c5 (`RoomAtOther`), team/w3 5ceb19a85119
(`FarStmt`), team/w1 e3fdac3a1487 (`proposals/w1-trimroom` `RoomFlanks`, `proposals/w1-trimfar` `RegionFar`). -/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

noncomputable section

open MeasureTheory Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4BorelChart

open Choice

theorem trimAltChoice_redraw (pastHalf : PastHalf .redraw)
    (farK : Every .redraw fun _ J₁ _ _ _ _ _ _ _ _ _ => (J₁.box .redraw).F.K.Nonempty) :
    TrimAltChoiceStep .redraw := by
  have sideOrder : SideOrder .redraw := sideOrder_of_farTailOwnSide tw_farTailOwnSide
  have tails : TailsOffWall .redraw := tw_tailsOffWall
  have offB : OffB .redraw := N11_4Path.offB_redraw
  have room : Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
      ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
        Room J₀ J₁ x₀ (trim J₀ J₁ .redraw x) := by
    intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
    have flankOff := roomFlankOff J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
    have flankWall := roomFlankWall J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
    have off := roomBoxOff J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
    have meets := roomMeetsBox J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
    exact
      { across := roomAcross J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
        flankSimple := roomFlankSimple J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
        flankOff := flankOff
        flankWall := flankWall
        flankNeg := flankNeg_of sideOrder tails offB pastHalf J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
          flankOff flankWall off meets
        flankOffRay := flankOffRay_of sideOrder tails offB pastHalf J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx
          hs off meets
        boxOff := off
        baseFlank := roomBaseFlank J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
        baseBox := roomBaseBox J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
        baseNear := roomBaseNear J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs
        meetsBox := meets
        atFirst := atFirst_of sideOrder tails offB pastHalf J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c x hx hs off
          meets
        atOther := atOther_of J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c
          (farK J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ st a b c) x hx hs }
  exact choiceStep_of_parts (measStep .redraw)
    (existsStep_of_path .redraw (pathStep_of .redraw sideOrder pastHalf tails offB finish_redraw))
    (keyStep .redraw) (fieldsStep .redraw)
    (geomStep_redraw_of_parts (roomFactsStep_of room) endsStep chartStep)

end IGBlueprint.Lib.N11_4

#print axioms IGBlueprint.Lib.N11_4.trimAltChoice_redraw
