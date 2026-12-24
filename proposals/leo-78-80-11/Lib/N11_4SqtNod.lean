import IGBlueprint.Lib.N11_4SqtAll
import IGBlueprint.Lib.N11_4Lrc
import IGBlueprint.Lib.N11_4LrsTop

/-! # Node 11.4 from the first gates

`n11_4_ofGates`: the text of node 11.4 from `FirstGatesF .redraw` and the labels with room, `RoomScheme`: the walks are `walkFor`. The labels with the first form of
the room clause are proved, `N11_4Lrs.roomScheme₀`; the clause which the gates ask now says more. -/

set_option autoImplicit false
open Filter

namespace IGBlueprint.Lib.N11_4Sqt
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- **Node 11.4 from the first gates and the labels with room.** -/
theorem n11_4_ofGates (hS : N11_4Lrc.RoomScheme) (hG : N11_4Tfg.FirstGatesF .redraw)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme,
          (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧
          Factorization A p k L :=
  N11_4Lrc.n11_4_ofG walkFor hS hG k hk p hp hw

end IGBlueprint.Lib.N11_4Sqt
