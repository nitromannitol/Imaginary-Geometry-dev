import IGBlueprint.Lib.N11_4TgbTxt
import IGBlueprint.Lib.N11_4TgaEnd
import IGBlueprint.Lib.N11_4TtpFin
import IGBlueprint.Lib.N11_4Tbo
import IGBlueprint.Lib.N11_4LrwTop
import IGBlueprint.Lib.N11_4SqtNod

/-! # Node 11.4 from the open parts of the first gates

The gates come from L1 (`HullStep`, `N11_4Tga.trimGate_of_hull`; closed gates by `trimGate_closed`), the alternative chord from the six steps of `N11_4TrimAltParts`. -/

set_option autoImplicit false
open Filter

namespace IGBlueprint.Lib.N11_4Tgb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- The first gates from the parts. -/
theorem firstGatesF_ofNear (hG : N11_4Tga.HullStep .redraw) (hC : N11_4Tgb.TrimAltChoiceStep .redraw) (hU : N11_4Tgb.TrimAltRegionStep .redraw)
    (hW : N11_4Tgb.TrimAltWordStep .redraw) (hA : N11_4Tgb.TrimAltAgreeStep .redraw) (hO : N11_4Tgb.TrimAltOrderStep .redraw)
    (hR : N11_4Tgb.TrimAltReadStep .redraw) : N11_4Tfg.FirstGatesF .redraw :=
  firstGatesF_of_pictures (trimAltPicturesF_of_parts (N11_4Tga.trimGate_of_hull hG) (trimAltStmt_ofNear hC hU hW hA hO hR) N11_4Ttp.trimTip_redraw) N11_4Tbo.clearPicBorel

/-- **Node 11.4 from the open parts.** -/
theorem n11_4_ofNear (hG : N11_4Tga.HullStep .redraw) (hC : N11_4Tgb.TrimAltChoiceStep .redraw)
    (hU : N11_4Tgb.TrimAltRegionStep .redraw) (hW : N11_4Tgb.TrimAltWordStep .redraw) (hA : N11_4Tgb.TrimAltAgreeStep .redraw)
    (hO : N11_4Tgb.TrimAltOrderStep .redraw) (hR : N11_4Tgb.TrimAltReadStep .redraw)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme,
          (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧
          Factorization A p k L :=
  N11_4Sqt.n11_4_ofGates N11_4Lrw.roomScheme (firstGatesF_ofNear hG hC hU hW hA hO hR) k hk p hp hw

end IGBlueprint.Lib.N11_4Tgb
