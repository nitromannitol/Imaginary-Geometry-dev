import IGBlueprint.Lib.N11_4TgbNod
import IGBlueprint.Lib.N11_4TgeTop
import IGBlueprint.Lib.N11_4TgcTop

/-! # Node 11.4 from the three parts which are open

L1 (`N11_4Tge.hullStep`), the closed gates (`trimGate_closed`), the locality clause (`N11_4Tgc.trimAltAgreeStep`), the order (`N11_4Tgq.trimAltOrder_redraw`) and the
readings (`N11_4Tgd.trimAltRead_redraw`) are theorems. Left are the completions, the region and the word of the alternative chord. -/

set_option autoImplicit false
open Filter

namespace IGBlueprint.Lib.N11_4Tgp
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- **Node 11.4 from the three open parts.** -/
theorem n11_4_ofThree (hC : TrimAltChoiceStep .redraw) (hU : TrimAltRegionStep .redraw) (hW : TrimAltWordStep .redraw)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme,
          (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧
          Factorization A p k L :=
  N11_4Tgb.n11_4_ofNear N11_4Tge.hullStep hC hU hW N11_4Tgc.trimAltAgreeStep N11_4Tgq.trimAltOrder_redraw N11_4Tgd.trimAltRead_redraw k hk p hp hw

end IGBlueprint.Lib.N11_4Tgp
