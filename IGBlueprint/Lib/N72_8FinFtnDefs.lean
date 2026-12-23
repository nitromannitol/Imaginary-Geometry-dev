import IGBlueprint.Lib.N72_8FinInnDefs
import IGBlueprint.Lib.N72_7FinFkrDefs

/-!
# Node 72.8, `FootRun`: the texts

`OffRun`: the bank follows a walk with the constant `0` through its time `e`, and the chart stays off the real line. This gives `Zero` (72.8) and `Visit` (72.7).
Above the critical weight nothing new is needed. At the critical weight `FootCrit` does not suffice: `Visit` has no clause on the open disk of the collision. `CritFoot` is what is
needed there. `CarryR` is `Fkr.CarryP` with the conclusion `OffRun` for `Visit`; it is the only one of the eight parts of `FootCrit` that changes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ftn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_7Fin (Cur)
open IGBlueprint.Lib.N72_7Fin.Fkr (Copied SpotP WalkedP OuterP cp)
open IGBlueprint.Lib.N72_8Fin.Inn

/-- The points off the real line. -/
def offR : Region := {z | z ∉ range realPt}

/-- **The bank of side `s` follows a walk with the constant `0` through its time `e`**, in a chart off the real line. -/
def OffRun (S : WalkTests) (p : ConeProfile) (x : DiskPair) (d : IGBlueprint.ConeCollision) (s : Side) (e : ℝ) : Prop :=
  ∃ l ∈ Ioo (0 : ℝ) e, ∃ r ∈ Ioo e 1, Inn.Runs 0 offR univ (ins d) p S x (s.θ+π) (banks p x s) l r

/-- **The constant is `0` at the foot, at the critical weight**: `Inn.FootRun` for the profiles with `p.c = crit p.K`. -/
def CritFoot : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ e ∈ Ioo (0 : ℝ) 1, (banks p x .right).run e = d.embed (realPt d.foot) → Zero S p x d .right e

/-- **`Fkr.CarryP` with the clause on the open disk of the collision** (not random). -/
def CarryR : Prop := ∀ p (S : WalkTests) (x : DiskPair) (d : IGBlueprint.ConeCollision), Fit p → p.c = crit p.K → N72_3Fin.Good p x.1 → shape p x (banks p x) → Cur p S x d → Copied d →
  ∃ N ∈ 𝓝 (realPt (1 + d.foot)), ∀ (g : HField) (φ : SphereMap) (e : ℂ → ℝ) (V : Window) (O : Region) (Q v₀ v₁ σ₀ σ₁ : ℝ), (cp p.K g).trace ⊆ closure half →
    SpotP p (x.1.W (T p x.1)) d g φ e V O Q v₀ v₁ σ₀ σ₁ → φ '' closure half ⊆ N → (∀ A, OuterP (cp p.K g) Q v₁ A → WalkedP p.K S g Q A) →
      ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t = d.embed (realPt d.foot) → OffRun S p x d .right t

end IGBlueprint.Lib.N72_8Fin.Ftn
