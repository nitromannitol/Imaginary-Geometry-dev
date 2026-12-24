import IGBlueprint.Lib.N11_4SqtAll
import IGBlueprint.Lib.N11_4Lrc
import IGBlueprint.Lib.N11_4LrsTop

/-! # Node 11.4 from the first gates

`n11_4_ofGates`: the text of node 11.4 from `FirstGatesF .redraw` alone: the walks are `walkFor`, the labels with room are `N11_4Lrs.roomScheme`. -/

set_option autoImplicit false
open Filter

namespace IGBlueprint.Lib.N11_4Sqt
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- **Node 11.4 from the first gates.** -/
theorem n11_4_ofGates (hG : N11_4Tfg.FirstGatesF .redraw)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme,
          (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧
          Factorization A p k L :=
  N11_4Lrc.n11_4_ofG walkFor N11_4Lrs.roomScheme hG k hk p hp hw

end IGBlueprint.Lib.N11_4Sqt
