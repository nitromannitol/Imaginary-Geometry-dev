import IGBlueprint.Lib.N11_4TgbTxt
import IGBlueprint.Lib.N11_4TrimFirstF

/-! # Node 11.4: the readings of the alternative chord, with the room of the first junction

Without a premise on the first junction its middle label may be used by no chord (`midK = ∅`); then nothing keeps a flank off the
crossing of the first box, and at the common points the chord of the path may read anything (`MidChord.OK` says nothing there), while the alternative chord reads `r₀ s`.
The text of `N11_4TrimAltParts` now has the premise `J₀.LabelRoom κ`, whose first clause is `J₀.FarArc κ`; the names of `N11_4Tgd` are abbreviations.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

abbrev TrimAltReadStep (κ : Shape) : Prop := N11_4.TrimAltReadStep κ
theorem read_of_near {κ : Shape} (h : N11_4Tgb.TrimAltReadStep κ) : TrimAltReadStep κ := h

abbrev TrimAltStmt (κ : Shape) : Prop := N11_4.TrimAltStmt κ

/-- **`TrimAltStmt` from the six statements.** -/
theorem trimAltStmt_ofNear {κ : Shape} (hC : N11_4Tgb.TrimAltChoiceStep κ) (hG : N11_4Tgb.TrimAltRegionStep κ)
    (hW : N11_4Tgb.TrimAltWordStep κ) (hA : N11_4Tgb.TrimAltAgreeStep κ) (hO : N11_4Tgb.TrimAltOrderStep κ) (hR : TrimAltReadStep κ) :
    TrimAltStmt κ := trimAltStmt_of_parts hC hG hW hA hO hR

end IGBlueprint.Lib.N11_4Tgd
