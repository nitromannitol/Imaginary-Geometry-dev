import IGBlueprint.Lib.N72_8FinGoiDefs
import IGBlueprint.Lib.N43_2FinDefs
import IGBlueprint.Lib.N28_4FinGerm

/-!
# Node 72.8: the weaker clause for the banks

A bank has no clear walk at the landings of a wall on the old lap, nor at the seam. So a bank is asked only to ride:
* `Rid C p x s X t`: over the half-plane, near its time `t`, the curve `X` rides on ONE strand of the angle of the side `s`, on both sides of `t`, in the field of the pair `x` in the
  plane of the banks (`Goi.Rides`, `Goi.plane`). The restarts of the strand are in the fixed carrier `C`. At a real time nothing is asked.
* `ClearP`, `SeenP`: `Clear`, `Seen`, but a real point near the walk may also go to the earlier part of the curve.
* `Held'`: a chord which rides at its inner times and is `SeenP` at its real times.
* `RidOfSeen` (G1), `GoOfRid` (G2): the two parts for the points over the half-plane.
* `Along`: near its time `t` a curve runs along one ray of a field of the half-plane; this is what 62.8 and the merging rule give. `RayRid` (R3): then it rides.

**Turns.** `Rides C k θ` and `Rides C k (θ + 2πm)` say the same, since the lift `a` of a ride is fixed only up to `2πm`. So no clause on turns is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Ahead)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Rigid Reads)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full passageField Calibrated)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)

/-- A rigid carrier of samples; there is one for each flowing `k` (`N62_8Fin.rigidStep`). -/
structure Rig (k : ℝ) (C : Set Sample) : Prop where
  carrier : Carrier k C
  rigid : Rigid k C
  reads : ∀ q ∈ C, Reads k q.1 q.2.2

/-- **Over the half-plane, near its time `t`, the curve `X` rides on one strand of the angle of the side `s`**, in the field of the pair in the plane of the banks. -/
def Rid (C : Set Sample) (p : ConeProfile) (x : DiskPair) (s : Side) (X : Curve) (t : ℝ) : Prop :=
  ∀ P ∈ H, X.run t = pt P → ∃ δ > 0, ball P δ ⊆ H ∧ InjOn (localCoord coneProjection) (ball P δ) ∧
    ∀ W : Window, points W ⊆ ball P δ → P ∈ points W → Goi.Rides C (dual p.K) s.θ (Goi.plane p x W) X t

/-- `N72_6Fin.Clear`, but a real point near the piece may also go to the part of the curve before the time `l`. -/
def ClearP (p : ConeProfile) (T : WalkTests) (x : DiskPair) (θ : ℝ) (B : Curve) (l r : ℝ) : Prop :=
  ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (b : Steps) (u : BoundaryPlan)
    (O : Region) (V : Window) (G : HField),
    ChordChart f U (f (pt 0)) (f pole) ∧ U ⊆ half ∧ InjOn coneProjection U ∧
    Lift H (localCoord f) a ∧ b.valid ∧ u.valid ∧ b.permits (dual p.K) u ∧
    (∀ y ∉ b.changes, ∀ t : ℝ, f (realPt y) = realPt t → ¬p.realMark t →
      Tendsto a (𝓝[H] (y : ℂ)) (𝓝 (a y)) ∧ b.value y = p.coverHeight t-chi (dual p.K)*a y) ∧
    (∀ y t : ℝ, f (realPt y) = realPt t → p.realMark t → y ∈ b.changes) ∧
    (∀ y : ℝ, realPt y ∈ O → f (realPt y) ∈ frontier half ∨ f (realPt y) ∈ (B.part 0 l).trace) ∧
    IsOpen O ∧ onSphere V = O ∩ half ∧ G ∈ T b u ∧
    restrictField V G = restrictField V (passageField p x f a) ∧
    ∃ n < u.length, (∀ i ∈ u.drop n, i.θ = θ-π) ∧
      let R := (Outward.result (dual p.K) b u G).state.past
      let C := (Outward.result (dual p.K) b (u.take n) G).state.past
      ∃ c ∈ unitInterval, ∃ q ∈ Icc c 1, ∃ w ∈ Icc q 1, R.part 0 c = C ∧
        (R.part q w).trace ⊆ O ∧ (R.part q w).map f = B.part l r ∧
        Calibrated f a B R (Ioo l r) (Ioo q w)

/-- `Seen` with `ClearP`. -/
def SeenP (p : ConeProfile) (S : WalkTests) (x : DiskPair) (s : Side) (X : Curve) (t : ℝ) : Prop :=
  ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, ClearP p S x (s.θ+π) X l r

/-- **A chord which rides at its inner times and is seen at its real times.** -/
structure Held' (C : Set Sample) (p : ConeProfile) (S : WalkTests) (x : DiskPair) (s : Side) (X : Curve) : Prop where
  simple : X.Simple
  half : halfChord X
  inner : ∀ t ∈ Ioo (0 : ℝ) 1, Rid C p x s X t
  real : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, X.run t = realPt y → SeenP p S x s X t

/-- **G1: a curve which is seen rides.** There is no exceptional sample and no exceptional time. -/
def RidOfSeen : Prop := ∀ p : ConeProfile, p.good → ∀ C, Rig (dual p.K) C → ∃ S : WalkTests, Full (dual p.K) S ∧
  ∀ (x : DiskPair) (s : Side) (X : Curve), X.Simple → ∀ t ∈ Ioo (0 : ℝ) 1, SeenP p S x s X t → Rid C p x s X t

/-- **G2: two curves which ride at the end of a common start go on together**, in two samples whose fields agree in `U`. -/
def GoOfRid : Prop := ∀ p : ConeProfile, p.good → ∀ C, Rig (dual p.K) C → ∀ (x y : DiskPair) (s : Side) (X Y : Curve), X.Simple → Y.Simple →
  ∀ U : Window, restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y) →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, X.part 0 t = Y.part 0 v → X.run t ∈ half → coneProjection (X.run t) ∈ onSphere U →
      Rid C p x s X t → Rid C p y s Y v → Ahead X Y t v

/-- **Near its time `t` the curve `A` runs along the ray from `z`** of the angle `θ` in the field `h` of the half-plane with the data `b`. -/
def Along (k θ : ℝ) (b : Steps) (z : ℂ) (h : HField) (A : Curve) (t : ℝ) : Prop :=
  ∃ τ ∈ Lv k θ b z h, Germ (fun r => value (A.run r)) (Xr k θ b z h) t τ

/-- **R3: a curve which runs along a ray rides.** So a ray, given by 62.8 or by the merging rule, is enough for `Rid`. -/
def RayRid : Prop := ∀ K : ℝ, 4 < K → ∀ C : Set Sample, Rig (dual K) C → ∀ (θ : ℝ) (b : Steps), b.valid → ∀ z ∈ H, ∀ᵐ h ∂b.law,
  ∀ A : Curve, A.Simple → ∀ t ∈ Ioo (0 : ℝ) 1, Along (dual K) θ b z h A t → Goi.Rides C (dual K) θ h A t

end IGBlueprint.Lib.N72_8Fin
