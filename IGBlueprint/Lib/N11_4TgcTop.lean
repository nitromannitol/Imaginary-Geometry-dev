import IGBlueprint.Lib.N11_4TgcAsm
import IGBlueprint.Lib.N11_4TgdFin
import IGBlueprint.Lib.N11_4TgqOrd

/-! # `TrimAltStmt` with the locality clause for open sets (node 11.4)

`TrimAltStmt` is `N11_4.TrimAltStmt`, which now has `IsOpen Z →` in the locality clause; `trimAltStmt_ofOpen` is its root; `trimAltStmt_ofRest` puts in the locality clause, the order and the reading, which are proved. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart

/-- **The alternative chord**: the text of `N11_4TrimGateStmt`. -/
abbrev TrimAltStmt (κ : Shape) : Prop := N11_4.TrimAltStmt κ

/-- **`TrimAltStmt` from the six statements.** -/
theorem trimAltStmt_ofOpen {κ : Shape} (hC : N11_4Tgb.TrimAltChoiceStep κ) (hG : N11_4Tgb.TrimAltRegionStep κ)
    (hW : N11_4Tgb.TrimAltWordStep κ) (hA : TrimAltAgreeStep κ) (hO : N11_4Tgb.TrimAltOrderStep κ) (hR : N11_4Tgd.TrimAltReadStep κ) :
    TrimAltStmt κ := trimAltStmt_of_parts hC hG hW hA hO hR

/-- **`TrimAltStmt .redraw`** from the three statements about one chord which are left; the locality clause, the order of the accesses and the reading are proved. -/
theorem trimAltStmt_ofRest (hC : N11_4Tgb.TrimAltChoiceStep .redraw) (hG : N11_4Tgb.TrimAltRegionStep .redraw) (hW : N11_4Tgb.TrimAltWordStep .redraw) :
    TrimAltStmt .redraw :=
  trimAltStmt_ofOpen hC hG hW trimAltAgreeStep N11_4Tgq.trimAltOrder_redraw N11_4Tgd.trimAltRead_redraw

end IGBlueprint.Lib.N11_4Tgc
