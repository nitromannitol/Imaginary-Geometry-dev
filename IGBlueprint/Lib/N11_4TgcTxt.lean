import IGBlueprint.Lib.N11_4TgbTxt

/-! # Node 11.4: the locality clause of the alternative chord, for OPEN sets `Z` (TEXT CHANGE)

`ChordData.matchesAt` compares two charts by `InverseOn b.f half ∘ a.f`, and `InverseOn` is `Classical.epsilon`: off the region of `b` it is ONE unspecified point
(`off_eq`).  If that point is a boundary point of `half`, two chords may agree in a set `Z` which is one point `p` although their regions lie on different
sides of `p`; the alternative chords have other charts and do not agree there.  For an open `Z` the regions are equal near `p` and this cannot happen.
The text of `N11_4TrimAltParts` has `IsOpen Z →`, and with the premises `LabelRoom` which `TrimAltStmt` has too (without them the path may touch a
flank and cut off a pocket which the alternative chord does not lose). The clause is used for `Z = J.e.near a` only (`N11_4RtmTwn`). -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart

/-- Off the two regions the two inverse charts take the same unspecified value. -/
theorem off_eq {f g : SphereMap} {U V : Region} {y z : Sph} (hy : y ∉ f '' U) (hz : z ∉ g '' V) : InverseOn f U y = InverseOn g V z := by
  have h1 : (fun x => x ∈ U ∧ f x = y) = fun _ => False := funext fun x => propext ⟨fun h => hy ⟨x, h⟩, False.elim⟩
  have h2 : (fun x => x ∈ V ∧ g x = z) = fun _ => False := funext fun x => propext ⟨fun h => hz ⟨x, h⟩, False.elim⟩
  unfold InverseOn
  rw [h1, h2]

/-- **The locality clause**, for open sets: the text of `N11_4TrimAltParts`. -/
abbrev TrimAltAgreeStep (κ : Shape) : Prop := N11_4.TrimAltAgreeStep κ

theorem agree_of_all {κ : Shape} (h : N11_4Tgb.TrimAltAgreeStep κ) : TrimAltAgreeStep κ := h

end IGBlueprint.Lib.N11_4Tgc
