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

`trimAltChoice_redraw : TrimAltChoiceStep .redraw`, over group L's statements of 9c19ad907a0a (the field
`path_half` of `MidChord.OK` and the crossing `F.K.Nonempty` in `LabelRoom`).

Compiled over the common farm of team/w2 for those statements, with `N11_4TrimChoiceStart`, `Deep` and `Finish` of
team/c1 e5b2b41d7064 and `N11_4TrimChoiceSel` of team/c3 e367e02e2. -/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

noncomputable section

open MeasureTheory Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4BorelChart

open Choice

theorem trimAltChoice_redraw : TrimAltChoiceStep .redraw := by
  have pastHalf : PastHalf .redraw := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx => hx.path_half
  have farK : Every .redraw fun _ J₁ _ _ _ _ _ _ _ _ _ => (J₁.box .redraw).F.K.Nonempty :=
    fun _ _ _ _ _ _ _ _ _ _ _ st _ _ _ => st.room₁.2.2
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
