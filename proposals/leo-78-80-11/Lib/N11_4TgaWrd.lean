import IGBlueprint.Lib.N11_4FarArc
import IGBlueprint.Lib.S2_N11_4ArrStage
import IGBlueprint.Lib.S2_N11_4Stop

/-! # Node 11.4: what the joins ask of a junction for its first gates

`J.Room κ` is what the statements of the first gates ask of a junction: the room clause `LabelRoom κ` (`N11_4LabelRoom`), of which a crossing which goes far,
`FarArc κ`, is a part. The joins `N11_4Lrc*`, `N11_4Tfa*` pass on `Room` only, so a change of the clauses touches this file, and the
places where `Room` is made and used.

`farArc_of_used`: `FarArc` is no demand on the labels: a chord which uses the label of the box gives the crossing. -/

set_option autoImplicit false

open Set

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib

/-- The clauses on a junction under which there are first gates. -/
def Junction.Room (J : Junction) (κ : Shape) : Prop := J.LabelRoom κ

/-- **A used label has a crossing which goes far.** -/
theorem farArc_of_used {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {c : Curve} (hu : Uses (J.box κ).X J.e c) : J.FarArc κ := by
  obtain ⟨h1, -, h3⟩ := box_data hJ hκ
  obtain ⟨t, -, hK, hfar, -⟩ := h3 c hu
  have hv := h1.valid.1
  have h := (stop_tip (h1.box ▸ hv : (J.box κ).X.B.valid) hu.2.2.1).1
  refine ⟨_, hK, ?_, ?_⟩
  · rw [N1_1J.part_start, h1.box]
    exact h
  · rw [N1_1J.part_finish]
    exact hfar

theorem Junction.room_of {J : Junction} {κ : Shape} (h : J.LabelRoom κ) : J.Room κ := h

end IGBlueprint.Lib.N11_4
