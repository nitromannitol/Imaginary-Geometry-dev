import IGBlueprint.Lib.N72_8FinInnDefs
import IGBlueprint.Lib.N72_8FinLstInv

/-!
# Node 72.8, `SlitRun`: the parts

At a time over the open disk of the collision the bank follows, up to a constant, a walk started at its own tip shortly before. Two independent parts:
* `RideRun` (rides give walks): for each full family of tests `S` there is a carrier `C` such that a simple half chord which rides at the time `t` on a strand with samples in `C`, in the field of
  the banks and with ANY angle, follows near `t` a walk of `S`, up to a constant. No probability is left in the conclusion: it holds for each pair `x`.
* `WallRide` (random, in the disk after the collision with the driver `0`): each wall rides at each time over the open half-plane, with some angle, in the field in turns `dfl`.

A constant of the field is the same as a change of the angle of the ride, so "with some angle" is "up to a constant". `N72_8FinSlrAsm`: `SlitRun` from the two parts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Slr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N72_3Fin (Fit Root)
open IGBlueprint.Lib.N72_4Fin (one dfl)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open Goi (Rides plane)

/-- **Rides give walks, up to a constant.** `W` is a window of the plane of the banks over which the projection is injective; `N` is a small neighbourhood of the point of the curve. -/
def RideRun : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → ∀ s : Side, ∃ C : Set Sample, Carrier (dual p.K) C ∧
  ∀ (x : DiskPair) (X : Curve), X.Simple → halfChord X → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ P ∈ H, X.run t = pt P →
    ∀ (W : Window) (θ : ℝ), points W ⊆ H → P ∈ points W → InjOn (localCoord coneProjection) (points W) → Rides C (dual p.K) θ (plane p x W) X t →
      ∀ N : Region, IsOpen N → X.run t ∈ N → ∀ E : Region, ∃ m, ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, Inn.Runs m N half E p S x (s.θ+π) X l r

/-- **The walls of the driver `W` in the disk with the field `g` ride**, with some angle, at all times over the open half-plane. -/
def WRides (p : ConeProfile) (C : Set Sample) (W : ℝ≥0 → ℝ) (g : DiskField) : Prop :=
  ∀ (Y : Curve) (Z : BankPair) (q : ℝ) (V : Chamber), Root p.K (p.r = p.a₀) (Lst.bar W) Y Z q V → ∀ (s : Side), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ H, (Z s).run t = pt z →
    ∃ r ∈ Ioo (0 : ℝ) (1/2), ball z r ⊆ H ∧ ∃ θ : ℝ, Rides C (dual p.K) θ (dfl p (W 0) g s (win (ball z r))) (Z s) t

/-- **The walls ride almost surely**, for the driver `0` at the time of the collision. -/
def WallRide : Prop := ∀ p, Fit p → ∀ C : Set Sample, Carrier (dual p.K) C → ∀ᵐ u ∂one p 0,
  AllGen u.1.W → Tendsto (Lst.bar u.1.W).tip atTop (𝓝 0) → WRides p C u.1.W u.2

end IGBlueprint.Lib.N72_8Fin.Slr
