import IGBlueprint.Lib.N11_4LabelRoom
import IGBlueprint.Lib.N11_4GekTop

/-! # Node 11.4: the condition on the labels which gives the room clause

`LabelRoom` (`N11_4LabelRoom`) speaks of the central arcs `midK`, `edgeK` of a junction, and these are chosen; for a bad choice (a middle arc which goes round
its own box) it is false. So `Roomed A p e L` asks for ONE choice of the models of the labels `A` at the end `e`, such that every junction with these models
which is `OK`, and whose first middle is used by a chord, has room, at both shapes of the middle box: beside the shields (`.redraw`) and beside the
walls (`.free`). `AdmRoom` is `AdmUsedK` with this at both ends. The join needs nothing else; `SchemeFor AdmRoom` is to be supplied. -/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N11_4Lrc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- **One choice of models for the labels of one end, whose junctions have room.** -/
def Roomed (A : Labels) (p : Profile) (e : End) (L : ℝ) : Prop :=
  ∃ (N : ℕ) (H δ σ : ℝ) (mid : Fin A.m → BoxData) (edge : Fin A.w → Side → BoxData)
    (midK : Fin A.m → Set Curve) (edgeK : Fin A.w → Side → Set Curve),
    Models A p e L N H δ mid edge ∧ Central A p e L σ midK edgeK ∧
    ∀ (i : Fin A.m) (h : Fin A.w) (j : Fin A.m) (a b : ℕ),
      let J : Junction := ⟨A, p, e, L, N, H, δ, σ, mid, edge, midK, edgeK, i, h, j, a, b⟩
      J.OK → (∃ c, Uses (A.mid i) e c) → J.LabelRoom .redraw ∧ J.LabelRoom .free

/-- **The condition on the labels**: `AdmUsedK`, and models with room at both ends. -/
def AdmRoom (p : Profile) (L : ℝ) (A : Scheme) : Prop := N11_4Gek.AdmUsedK p L A ∧ ∀ e, Roomed (A e) p e L

variable {p : Profile} {L : ℝ} {A : Scheme}

theorem AdmRoom.kept (h : AdmRoom p L A) : N11_4Gek.AdmUsedK p L A := h.1

theorem AdmRoom.roomed (h : AdmRoom p L A) (e : End) : Roomed (A e) p e L := h.2 e

/-- What is to be supplied for the labels: the labels exist, with room. -/
def RoomScheme : Prop := R11w.Jn.SchemeFor AdmRoom

end IGBlueprint.Lib.N11_4Lrc
