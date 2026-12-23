import IGBlueprint.Lib.N72_8FinHeldDefs

/-!
# Node 72.8, `InnerOpen` and `InnerVisit`: the parts

`Runs m N M E`: `Passes`, but the field of the walk is the passage field PLUS the constant `m`, and there is no clause on the circle. The chart stays in `N`, the window in `M`, and where
the bank is in `E` the walk is in the open half-plane. With `m = 0` and `N` off the real line this is `Passes` (`Runs.passes`), and with `M = half` it is `Clear` (`Runs.clear`).

Before the seam the bank is a line of a plane field which is known only up to a constant. So each time has a walk with SOME constant `m`:
* `SlitRun` (random): at the times over the open disk of the collision. The walk starts at the tip of the bank shortly before.
* `LandRun` (random): at the landings with a positive gap. The walk is a probe of `N72_4Fin.Merge`.
* `RunUniq` (not random): two walks along one bank with a common time in `E` have the same constant. So `m` does not change along the bank.
* `FootRun`, `StartRun`, `CopyRun` (random): just before the end of the free part of the wall the constant is `0`. These are the walks of 72.7, with the clause on `E`.
* `CopyVisit`: at the critical weight the left bank follows its walk along the copy of the lap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_5Fin (passageField Calibrated)
open IGBlueprint.Lib.N72_7Fin (seam)

namespace Inn

/-- **`Passes` up to a constant `m`**, without the clauses on the circle. -/
def Runs (m : ℝ) (N M E : Region) (p : ConeProfile) (T : WalkTests) (x : DiskPair) (θ : ℝ) (B : Curve) (l r : ℝ) : Prop :=
  ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (b : Steps) (u : BoundaryPlan) (O : Region) (V : Window) (G : HField),
    ChordChart f U (f (pt 0)) (f pole) ∧ U ⊆ half ∧ InjOn coneProjection U ∧ f '' closure half ⊆ N ∧
    Lift H (localCoord f) a ∧ b.valid ∧ u.valid ∧ b.permits (dual p.K) u ∧
    IsOpen O ∧ O ⊆ M ∧ onSphere V = O ∩ half ∧ G ∈ T b u ∧
    restrictField V G = shift (restrictField V (passageField p x f a)) m ∧
    ∃ n < u.length, (∀ i ∈ u.drop n, i.θ = θ-π) ∧
      let R := (Outward.result (dual p.K) b u G).state.past
      let C := (Outward.result (dual p.K) b (u.take n) G).state.past
      ∃ c ∈ unitInterval, ∃ q ∈ Icc c 1, ∃ w ∈ Icc q 1, R.part 0 c = C ∧
        (R.part q w).trace ⊆ O ∧ (R.part q w).map f = B.part l r ∧ (∀ v ∈ Icc q w, f (R.run v) ∈ E → R.run v ∈ half) ∧
        Calibrated f a B R (Ioo l r) (Ioo q w)

/-- The open disk of the collision, on the cover. -/
def ins (d : IGBlueprint.ConeCollision) : Region := d.embed '' half

/-- The exceptional landings: at the critical weight, the left bank on the copy of the lap. -/
def Copy (p : ConeProfile) (d : IGBlueprint.ConeCollision) (s : Side) (y : ℝ) : Prop := p.c = crit p.K ∧ s = .left ∧ y ∈ Icc 0 (1 + d.foot)

/-- **At each time over the open disk the bank follows a walk, up to a constant.** -/
def SlitRun : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ t ∈ Ioo (0 : ℝ) c, (banks p x s).run t ∈ ins d →
    ∀ N : Region, IsOpen N → (banks p x s).run t ∈ N →
      ∃ m, ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, Runs m N half (ins d) p S x (s.θ+π) (banks p x s) l r

/-- **At each landing with a positive gap the bank follows a walk, up to a constant**, and the landing is a limit of times over the open disk. -/
def LandRun : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ t ∈ Ioo (0 : ℝ) c, ∀ y : ℝ, (banks p x s).run t = d.embed (realPt y) → ¬ Copy p d s y →
    (∀ ε > 0, ∃ t' ∈ Ioo (t - ε) t, (banks p x s).run t' ∈ ins d) ∧
    ∀ N : Region, IsOpen N → (banks p x s).run t ∈ N →
      ∃ m, ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, Runs m N univ (ins d) p S x (s.θ+π) (banks p x s) l r

/-- **The constant of a walk is determined by the bank** (not random). -/
def RunUniq : Prop := ∀ p, Fit p → ∃ S₀ : WalkTests, Full (dual p.K) S₀ ∧ ∀ (x : DiskPair) (B : Curve), B.Simple → halfChord B →
  ∀ (θ : ℝ) (E : Region), IsOpen E → E ⊆ half → ∀ m m' l r l' r' : ℝ, l ∈ Ioo (0 : ℝ) 1 → r ∈ Ioo l 1 → l' ∈ Ioo (0 : ℝ) 1 → r' ∈ Ioo l' 1 →
    Runs m univ univ E p S₀ x θ B l r → Runs m' univ univ E p S₀ x θ B l' r' →
      ∀ t ∈ Ioo l r, t ∈ Ioo l' r' → B.run t ∈ E → m = m'

/-- The bank of side `s` follows a walk with the constant `0` through its time `e`. -/
def Zero (S : WalkTests) (p : ConeProfile) (x : DiskPair) (d : IGBlueprint.ConeCollision) (s : Side) (e : ℝ) : Prop :=
  ∃ l ∈ Ioo (0 : ℝ) e, ∃ r ∈ Ioo e 1, Runs 0 univ univ (ins d) p S x (s.θ+π) (banks p x s) l r

/-- **The constant is `0` at the foot.** -/
def FootRun : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ e ∈ Ioo (0 : ℝ) 1, (banks p x .right).run e = d.embed (realPt d.foot) → Zero S p x d .right e

/-- **The constant is `0` at the start of the lap, above the critical weight.** -/
def StartRun : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ e ∈ Ioo (0 : ℝ) 1, (banks p x .left).run e = d.lap.start → Zero S p x d .left e

/-- **At the critical weight the constant is `0` at the copy of the foot.** -/
def CopyRun : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ e ∈ Ioo (0 : ℝ) 1, (banks p x .left).run e = d.embed (realPt (1 + d.foot)) → Zero S p x d .left e

/-- **At the critical weight the left bank follows its walk along the copy of the lap**, with the copy of the foot. -/
def CopyVisit : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x .left).run c = d.lap.start → ∀ t ∈ Ioo (0 : ℝ) c, ∀ y ∈ Icc 0 (1 + d.foot),
    (banks p x .left).run t = d.embed (realPt y) → Visit p S x .left (banks p x .left) t

end Inn
end IGBlueprint.Lib.N72_8Fin
