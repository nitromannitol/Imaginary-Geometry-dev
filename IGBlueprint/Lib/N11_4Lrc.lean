import IGBlueprint.Lib.N11_4LrcRed
import IGBlueprint.Lib.N11_4LrcTop
import IGBlueprint.Lib.N11_4TfaAll
import IGBlueprint.Lib.N11_4Jns

/-! # Node 11.4 from the walks, the first gates and the labels with room

`n11_4_ofM`: node 11.4 from the walks, the labels with room (`RoomScheme`) and the middle comparison between the shields for junctions with room.
`n11_4_ofG`: the middle comparison comes from the first gates (`FirstGatesF .redraw`, with the clause `LabelRoom`). The walks are asked for the labels
`AdmUsedK` alone. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Lrc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.R11w.Jn IGBlueprint.Lib.N11_4Gek

/-- **Node 11.4 from the walks, the labels with room and the middle comparison for junctions with room.** -/
theorem n11_4_ofM (hWalk : WalkFor AdmUsedK) (hS : RoomScheme) (hM : MiddleTrimAtL .redraw)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme,
          (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧
          Factorization A p k L :=
  n11_4_ofL (fun h => h.kept.used.protected) AdmRoom.roomed hS (walkFor_anti AdmRoom.kept hWalk) (redrawForRoom hM) R11w.Dns.densityRecord
    Lib.N11_4Wlk.departureStmtU (middleFreeL (middleAtL_of_trim hM)) (fun _ _ hk hp _ => R11w.Rup.readingsUp hk hp) k hk p hp hw

/-- **Node 11.4 from the walks, the labels with room and the first gates.** -/
theorem n11_4_ofG (hWalk : WalkFor AdmUsedK) (hS : RoomScheme) (hG : N11_4Tfg.FirstGatesF .redraw)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme,
          (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧
          Factorization A p k L :=
  n11_4_ofM hWalk hS (N11_4Tfa.middleTrimAtS_redraw hG) k hk p hp hw

end IGBlueprint.Lib.N11_4Lrc
