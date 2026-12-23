import IGBlueprint.Lib.N72_8FinHeldDefs
import IGBlueprint.Lib.N72_8FinFrhDefs
import IGBlueprint.Lib.N69_3FinJhl

/-!
# Node 72.8: the rays along the old side and along the walls, texts

All rays are rays of the outward field `out` of a frame of 72.2. One sheet up in the cover this field changes by `-p.r`, so the angles are those of the list `ang`.
* `OldRay` (R1): along the old right side a ray of the list runs on both sides of each inner time over the disc.
* `WallRay` (R2): the same for a bank in each excursion of a wall.
* `LandStage`, `StartStage`: a held stage runs through each landing, and through the start of the lap above the critical weight. No frame and no ray occurs in them.
* `AngStep` (not random): over the window of a frame some angle of the list is the right one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N72_7Fin (seam)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N69_3Fin (heldS)
open Goi (plane)

/-- **The angles of the sheets**: on the sheet `m` the bank of the side `s` is a ray of the frame's field of one of these angles. -/
def ang (p : ConeProfile) (s : Side) (m n : ℤ) : ℝ := s.θ + (-m * p.r + n * period (dual p.K)) / chi (dual p.K)

/-- The outward field of a frame. -/
def out (p : ConeProfile) (e : N72_2Fin.Frame) (x : DiskPair) : HField := centeredOut (dual p.K) (e.field x.2)

/-- The outward data of a frame. -/
def dat (p : ConeProfile) (e : N72_2Fin.Frame) : Steps := e.word.outerSteps p.K

/-- From the cover to the plane of the rays of a frame. -/
def tof (e : N72_2Fin.Frame) : SphereMap := fun q => exchange (InverseOn e.chart (closure half) (coneProjection q))

/-- **A ray runs along `A`**, on both sides of the time `t`: the ray from `z` of the angle `θ` in the outward field of the frame `e`. -/
def Runs (p : ConeProfile) (e : N72_2Fin.Frame) (x : DiskPair) (θ : ℝ) (z : ℂ) (A : Curve) (t : ℝ) : Prop :=
  ∃ τ ∈ Lv (dual p.K) θ (dat p e) z (out p e x), Germ (fun r => value (tof e (A.run r))) (Xr (dual p.K) θ (dat p e) z (out p e x)) t τ

/-- **A local inverse `F` of `tof e`** on the open set `D`, in which the angle `θ` of the frame's field is the angle of the side `s` in the field of the banks. -/
structure Cht (p : ConeProfile) (e : N72_2Fin.Frame) (x : DiskPair) (s : Side) (θ : ℝ) (D : Set ℂ) (F : ℂ → ℂ) (α : ℂ → ℝ) (W : Window) : Prop where
  opn : IsOpen D
  up : D ⊆ H
  diff : DifferentiableOn ℂ F D
  inj : InjOn F D
  maps : MapsTo F D (points W)
  half : points W ⊆ H
  proj : InjOn (localCoord coneProjection) (points W)
  lift : Lift D F α
  sec : ∀ z ∈ D, tof e (pt (F z)) = pt z
  fld : restrictField (win D) (out p e x) = coordField (win D) F α (chi (dual p.K)) (shift (plane p x W) ((s.θ - θ) * chi (dual p.K)))

/-- **The angle `θ` is right at the point `P` of the cover**, for the side `s`. -/
def Cal (p : ConeProfile) (e : N72_2Fin.Frame) (x : DiskPair) (s : Side) (θ : ℝ) (P : ℂ) : Prop :=
  ∃ D F α W, Cht p e x s θ D F α W ∧ ∃ z ∈ D, F z = P

/-- **Over the window of a frame an angle of the list is right.** Not random. -/
def AngStep : Prop := ∀ p, Fit p → ∀ e : N72_2Fin.Frame, e.Good p → ∀ (x : DiskPair) (s : Side), ∀ P ∈ H, coneProjection (pt P) ∈ e.O →
  ∃ m n : ℤ, Cal p e x s (ang p s m n) P

/-- **R1. Along the old right side**, at each inner time over the disc, a ray of the list runs on both sides, for each right angle of the list. The frames are chosen before the
sample. -/
def OldRay : Prop := ∀ p, Fit p → ∃ E : Set N72_2Fin.Frame, E.Countable ∧ (∀ e ∈ E, e.Good p) ∧ ∀ z : ℕ → ℂ, denseList hWin z →
  ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
    ∀ u ∈ Ioo (0 : ℝ) 1, coneProjection ((d.old .right).run u) ∈ disc → ∃ e ∈ E, coneProjection ((d.old .right).run u) ∈ e.O ∧
      ∀ m n : ℤ, Cal p e x .right (ang p .right m n) (value ((d.old .right).run u)) → ∃ i, Runs p e x (ang p .right m n) (z i) (d.old .right) u

/-- **R2. In each excursion of a wall** a ray of the list runs along the bank, in each frame whose window has the point, for each right angle of the list. -/
def WallRay : Prop := ∀ p, Fit p → ∀ e : N72_2Fin.Frame, e.Good p → ∀ z : ℕ → ℂ, denseList hWin z →
  ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
    ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ r ∈ Ioo (0 : ℝ) c, (banks p x s).run r ∈ d.embed '' half →
      coneProjection ((banks p x s).run r) ∈ e.O →
      ∀ m n : ℤ, Cal p e x s (ang p s m n) (value ((banks p x s).run r)) → ∃ i, Runs p e x (ang p s m n) (z i) (banks p x s) r

/-! ### The stages -/

/-- **The stage `Y` runs along `X` through its time `t`, on a half disc which stands on the old right side.** The chart `R.F` goes to the cover. The clock `σ` sends the times of `X` to
those of the path. Up to the time `t` the path is on the base or `X` is over the collision disk, and `X` is over the collision disk at times close to `t`. The base runs along the old
right side, after the projection, with the clock `ν`; it has the direction of the bank of the receiver. -/
structure StageOn (p : ConeProfile) (x : DiskPair) (d : IGBlueprint.ConeCollision) (s : Side) (X : Curve) (t : ℝ) (Y : HeldStage) (R : Receiver) (q : ℝ) (W : Window)
    (l r : ℝ) (σ ν : ℝ → ℝ) : Prop where
  rad : 0 < R.radius
  low : -2 < q
  read : OpenReading Y.w R.s R.base q
  cont : ContinuousOn R.F R.rim
  inj : InjOn R.F R.rim
  diff : DifferentiableOn ℂ (localCoord R.F) (points R.cap)
  lift : Lift (points R.cap) (localCoord R.F) R.arg
  up : points W ⊆ H
  proj : InjOn (localCoord coneProjection) (points W)
  fld : R.transports (dual p.K) s.θ (plane p x W) Y
  time : 0 < l ∧ l < t ∧ t < r ∧ r < 1
  clk : ContinuousOn σ (Icc l r)
  mono : StrictMonoOn σ (Icc l r)
  maps : MapsTo σ (Icc l r) (Ioo 0 1)
  at_ : Y.X.path.run (σ t) = realPt R.center
  run : ∀ v ∈ Icc l r, Y.X.path.run (σ v) ∈ R.rim ∧ R.F (Y.X.path.run (σ v)) = X.run v
  base : ∀ v ∈ Icc l t, Y.X.path.run (σ v) ∈ realPt '' R.base ∨ X.run v ∈ d.embed '' half
  near : ∀ l' ∈ Ico l t, ∃ v ∈ Ioo l' t, X.run v ∈ d.embed '' half
  oldc : ContinuousOn ν R.base
  oldm : ∀ a ∈ R.base, ∀ b ∈ R.base, R.s.sign * a < R.s.sign * b → ν a < ν b
  oldi : MapsTo ν R.base (Ioo 0 1)
  old : ∀ v ∈ R.base, coneProjection (R.F (realPt v)) = coneProjection ((d.old .right).run (ν v))

def StageAt (p : ConeProfile) (x : DiskPair) (d : IGBlueprint.ConeCollision) (s : Side) (X : Curve) (t : ℝ) (Y : HeldStage) : Prop :=
  ∃ R q W l r σ ν, StageOn p x d s X t Y R q W l r σ ν

/-- **A countable family of held stages over the cone**: words `w n`, and finite measures for the pair with the field of the stage. -/
structure Fam (p : ConeProfile) (w : ℕ → Word) (P : ℕ → Measure (DiskPair × HField)) : Prop where
  fin : ∀ n, IsFiniteMeasure (P n)
  law : ∀ n, (P n).map Prod.fst ≪ markedLaw p
  held : ∀ n, heldLaw (dual p.K) (P n) fun y => heldS (dual p.K) (w n, 0) y.2

/-- `Φ x d Q` holds almost surely at the increasing collision, for some family of stages. Here `Q Ψ` says: a stage of the family with `Ψ` is there, outside of null sets chosen before. -/
def Staged (p : ConeProfile) (Φ : DiskPair → IGBlueprint.ConeCollision → ((HeldStage → Prop) → Prop) → Prop) : Prop :=
  ∃ w P, Fam p w P ∧ ∀ G : ℕ → Set (DiskPair × HField), (∀ n, ∀ᵐ y ∂P n, y ∈ G n) → ∀ S : WalkTests, Full (dual p.K) S →
    AtCur p S fun x d => Φ x d fun Ψ => ∃ n g, (x, g) ∈ G n ∧ Ψ (heldS (dual p.K) (w n, 0) g)

/-- **A held stage runs through each landing before the seam** over the open disc; the copy of the lap at the critical weight is left out, as in `LandRid`. -/
def LandStage : Prop := ∀ p, Fit p → Staged p fun x d Q =>
  ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ t ∈ Ioo (0 : ℝ) c, ∀ y : ℝ, (banks p x s).run t = d.embed (realPt y) →
    (banks p x s).run t ∈ half → ¬(p.c = crit p.K ∧ s = .left ∧ y ∈ Icc 0 (1 + d.foot)) → Q (StageAt p x d s (banks p x s) t)

/-- **A held stage runs through the start of the lap** above the critical weight. -/
def StartStage : Prop := ∀ p, Fit p → crit p.K < p.c → Staged p fun x d Q =>
  ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start → Q (StageAt p x d .left (banks p x .left) t)

end IGBlueprint.Lib.N72_8Fin
