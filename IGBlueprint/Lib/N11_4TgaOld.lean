import IGBlueprint.Lib.N11_4LrcDefs
import IGBlueprint.Lib.N11_4LabelRoomImp

/-! # Node 11.4: the room clause in its first form

`Junction.LabelRoom₀` is the room clause as it stood before the gates were settled (12-23): the curve does not avoid the crossings `F.K` nor the middle of the
side `v`, it may go to any level, and it may reach a wall anywhere. The labels of the scheme have it: `N11_4Lrs.roomScheme₀ : RoomScheme₀` (`N11_4LrsTop`).
The clause which is asked now is `Junction.LabelRoom` (`N11_4LabelRoom`); it says more (`LabelRoom.old`). -/

set_option autoImplicit false
open Set

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib

namespace Junction

variable (J : Junction)

/-- `roomBlock` without the crossings `F.K`. -/
def roomBlock₀ (κ : Shape) (s : Side) : Set Sph :=
  closedPatches J.e (J.box κ).off (J.box κ).F.outer ∪ movedArcs J.e (J.box κ).off (J.box κ).K ∪
    ⋃ s' ∈ {s' : Side | s' ≠ s}, ⋃ Q ∈ J.flank κ s',
      boxAt J.e Q.off Q.X.B ∪ closedPatches J.e Q.off Q.X.broad ∪ movedArcs J.e Q.off Q.K

/-- `roomGoal` with the whole wall. -/
def roomGoal₀ (κ : Shape) (s : Side) : Set Sph :=
  match J.flank κ s with
  | some P => boxAt J.e P.off P.X.B
  | none => s.physicalRay

/-- The first form of the room clause. -/
def LabelRoom₀ (κ : Shape) : Prop :=
  ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ s : Side, ∃ γ : ℝ → Sph, ∃ t₀ ∈ Ioo (0 : ℝ) 1,
    ContinuousOn γ (Icc 0 1) ∧ (∀ u ∈ Ico (0 : ℝ) 1, γ u ∈ half) ∧
    (∀ u ∈ Icc 0 t₀, γ u ∈ dilation (Real.exp (J.e.sign * (J.box κ).off)) '' ((J.box κ).X.B.F '' roomStart)) ∧
    γ t₀ ∈ dilation (Real.exp (J.e.sign * (J.box κ).off)) ''
      ((J.box κ).X.B.F '' {z | z ∈ roomStart ∧ z.im = τ * s.sign * 2}) ∧
    Disjoint (γ '' Icc t₀ 1) (J.roomBlock₀ κ s) ∧ γ 1 ∈ J.roomGoal₀ κ s

variable {J}

theorem LabelRoom.old (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) (h : J.LabelRoom κ) : J.LabelRoom₀ κ := by
  obtain ⟨-, τ, hτ, H⟩ := labelRoom_earlier hJ hκ h
  refine ⟨τ, hτ, fun s => ?_⟩
  obtain ⟨γ, t₀, h0, h1, h2, h3, h4, h5, h6, -, -⟩ := H s
  refine ⟨γ, t₀, h0, h1, h2, h3, h4, h5.mono_right (union_subset_union_left _ subset_union_left), ?_⟩
  revert h6
  unfold roomGoal₀
  cases J.flank κ s with
  | none => exact fun h => h.1
  | some P => exact id

end Junction
end IGBlueprint.Lib.N11_4

namespace IGBlueprint.Lib.N11_4Lrc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- `Roomed` with the first form of the clause. -/
def Roomed₀ (A : Labels) (p : Profile) (e : End) (L : ℝ) : Prop :=
  ∃ (N : ℕ) (H δ σ : ℝ) (mid : Fin A.m → BoxData) (edge : Fin A.w → Side → BoxData)
    (midK : Fin A.m → Set Curve) (edgeK : Fin A.w → Side → Set Curve),
    Models A p e L N H δ mid edge ∧ Central A p e L σ midK edgeK ∧
    ∀ (i : Fin A.m) (h : Fin A.w) (j : Fin A.m) (a b : ℕ),
      let J : Junction := ⟨A, p, e, L, N, H, δ, σ, mid, edge, midK, edgeK, i, h, j, a, b⟩
      J.OK → (∃ c, Uses (A.mid i) e c) → J.LabelRoom₀ .redraw ∧ J.LabelRoom₀ .free

/-- `AdmRoom` with the first form of the clause. -/
def AdmRoom₀ (p : Profile) (L : ℝ) (A : Scheme) : Prop := N11_4Gek.AdmUsedK p L A ∧ ∀ e, Roomed₀ (A e) p e L

/-- The labels exist, with the first form of the clause; proved, `N11_4Lrs.roomScheme₀`. -/
def RoomScheme₀ : Prop := R11w.Jn.SchemeFor AdmRoom₀

end IGBlueprint.Lib.N11_4Lrc
