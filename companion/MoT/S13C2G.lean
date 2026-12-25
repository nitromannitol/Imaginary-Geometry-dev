import IGBlueprint.Lib.N29_7FinRun
import MoT.S13C2E
import MoT.S13C2F

/-!
# 13.C2: a list of the pieces whose entries are Borel functions of the labelled chain

The components are numbered by a dense sequence `e` (`S05M2.Lead`), so a piece is a pair (bead, number). Each datum of the
list is a Borel function of the chain of beads; the labels are `rank`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint
open MoT.S05M2 (cpt Lead)
open scoped Classical

namespace MoT.S13C2

variable {γ : ℝ} {V : Window} {n : ℕ} {A : (Fin n → Curve) → Side → Curve} {G : Set (Fin n → Curve)}

/-- Borel choices: for the point `e j` the set `D j` of the walls with a piece at `e j`, its code `σ j`, and the field `Φ j` in its chart. -/
structure Sel (γ : ℝ) (V : Window) {n : ℕ} (A : (Fin n → Curve) → Side → Curve) (G : Set (Fin n → Curve)) where
  e : ℕ → ℂ
  dense : DenseRange e
  D : ℕ → Set (Fin n → Curve)
  σ : ℕ → (Fin n → Curve) → Code
  Φ : ℕ → Fld V × (Fin n → Curve) → HField
  measD : ∀ j, MeasurableSet (D j)
  measσ : ∀ j, Measurable (σ j)
  measΦ : ∀ j, Measurable (Φ j)
  code : ∀ j, ∀ c ∈ D j, IsCode V (A c) (e j) (σ j c)
  all : ∀ j, ∀ c ∈ G, (∃ q, IsCode V (A c) (e j) q) → c ∈ D j
  field : ∀ j g, ∀ c ∈ D j, Φ j (g, c) = chg γ hWin (localCoord (σ j c).map) g

theorem exists_Sel (γ : ℝ) (hA : ∀ s, Measurable fun c => A c s) (hG : MeasurableSet G)
    (hgood : ∀ c ∈ G, S13C0.GoodWalls (A c)) : Nonempty (Sel γ V A G) := by
  choose D σ hD hσ hc hall using fun j => exists_sel (V := V) hA hG hgood (TopologicalSpace.denseSeq ℂ j)
  choose Φ hΦ hΦe using fun j => exists_field γ (hD j) (hσ j) (hc j)
  exact ⟨⟨_, TopologicalSpace.denseRange_denseSeq ℂ, D, σ, Φ, hD, hσ, hΦ, hc, hall, hΦe⟩⟩

namespace Sel

variable (S : Sel γ V A G) (r : RawChain (Dec V n)) (m : ℕ)

/-- The bead of the entry `m`. -/
def dat (_ : Sel γ V A G) (r : RawChain (Dec V n)) (m : ℕ) : ℝ × Dec V n := (r m.unpair.1).getD (0, 0, fun _ => default)

/-- The walls with a piece whose domain has the number `j`. -/
def D' (j : ℕ) : Set (Fin n → Curve) := S.D j ∩ {c | Lead S.e (gap V (A c)) j}

/-- The entry `m` is occupied. -/
def Occ : Prop := ∃ y ∈ {y : ℝ × Dec V n | y.2.2 ∈ S.D' m.unpair.2}, r m.unpair.1 = some y

/-- The time at which the left wall opens the piece `m`. -/
def b : ℝ := (S.σ m.unpair.2 (S.dat r m).2.2).2.2.2 .left 0

/-- The label of the piece `m`: first the bead, then the wall. -/
def L : ℝ := rank (S.Occ r) (fun j => toLex ((S.dat r j).1, S.b r j)) m

/-- The fields of the pieces. -/
def out : RawChain HField :=
  fun m => if S.Occ r m then some (S.L r m, S.Φ m.unpair.2 ((S.dat r m).2.1, (S.dat r m).2.2)) else none

/-- The list. -/
def data : CutData where
  idx m := m.unpair.1
  piece m := (S.σ m.unpair.2 (S.dat r m).2.2).piece V (A (S.dat r m).2.2) (S.e m.unpair.2)
  out := S.out r

end Sel

end MoT.S13C2
