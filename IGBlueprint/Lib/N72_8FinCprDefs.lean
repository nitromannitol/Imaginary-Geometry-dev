import IGBlueprint.Lib.N72_8FinRayDefs

/-!
# Node 72.8, B3: the stage at the copy of the foot, texts

At the critical weight the left bank comes to the old side at the copy of the foot, `d.embed (realPt (1 + d.foot))`, and goes on along the copy of the lap. Along the copy `OldRay` is
enough (`N72_8FinCpr`). At the copy of the foot itself a stage is needed, as at the foot (`N72_8FinFtrDefs`).
* `BackOn`: `FootOn` for a bank of either side. The base of the stage lies over the old right side, after the projection; so it may lie on another sheet.
* `CopyStage`: a stage of any given full set of samples comes along the left bank to the copy of the foot.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open Goi (plane)

/-- **The stage `Z` of the word `w` in the field `g` comes along the bank `X` of the side `s` to the old right side**, at the time `t` of `X`. The chart `R.F` of a half disc goes to the
cover; the clock `σ` sends the times of `X` in `[l, t]` to those of the path. The base lies over the old right side, with the clock `ν`; it runs towards the root and has the weight
`k - 4`. -/
structure BackOn (p : ConeProfile) (x : DiskPair) (d : IGBlueprint.ConeCollision) (s : Side) (X : Curve) (t : ℝ) (w : Word) (Z : Stage) (g : HField) (R : Receiver) (W : Window) (l : ℝ)
    (σ ν : ℝ → ℝ) : Prop where
  rad : 0 < R.radius
  read : OpenReading w R.s R.base (dual p.K - 4)
  cont : ContinuousOn R.F R.rim
  inj : InjOn R.F R.rim
  diff : DifferentiableOn ℂ (localCoord R.F) (points R.cap)
  lift : Lift (points R.cap) (localCoord R.F) R.arg
  up : points W ⊆ H
  proj : InjOn (localCoord coneProjection) (points W)
  fld : R.transports (dual p.K) s.θ (plane p x W) ⟨w, fun _ => 0, g, Z⟩
  time : 0 < l ∧ l < t
  clk : ContinuousOn σ (Icc l t)
  mono : StrictMonoOn σ (Icc l t)
  maps : MapsTo σ (Icc l t) (Ioo 0 1)
  at_ : Z.path.run (σ t) = realPt R.center
  run : ∀ v ∈ Icc l t, Z.path.run (σ v) ∈ R.rim ∧ R.F (Z.path.run (σ v)) = X.run v
  oldc : ContinuousOn ν R.base
  oldm : ∀ a ∈ R.base, ∀ b ∈ R.base, R.s.sign * a < R.s.sign * b → ν b < ν a
  oldi : MapsTo ν R.base (Ioo 0 1)
  old : ∀ v ∈ R.base, coneProjection (R.F (realPt v)) = coneProjection ((d.old .right).run (ν v))

/-- A stage in `E` comes along the bank `X` of the side `s` at the time `t` to the old right side. There its base lies over the point `q` of the old right side. -/
def BackAt (p : ConeProfile) (x : DiskPair) (d : IGBlueprint.ConeCollision) (s : Side) (E : Set (Word × (Stage × HField))) (X : Curve) (t : ℝ) (q : Sph) : Prop :=
  ∃ w Z g R W l σ ν, (w, (Z, g)) ∈ E ∧ BackOn p x d s X t w Z g R W l σ ν ∧ (d.old .right).run (ν R.center) = q

/-- **At the critical weight a stage of any given full set comes along the left bank to the copy of the foot**, for `K < 6`. (For `8 ≤ K` it is false, as `FootStage` was: the weight
`k - 4` is at most `-2` and the stage ends there. For `6 ≤ K` it is not needed: `Ftr.free_dense`.) -/
def CopyStage : Prop := ∀ p, Fit p → p.c = crit p.K → p.K < 6 → ∀ E : Set (Word × (Stage × HField)), MeasurableSet E →
  (∀ w : Word, w.ready → ∀ᵐ q ∂coupled (dual p.K) w, (w, q) ∈ E) → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
    ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x .left).run c = d.lap.start → ∀ t ∈ Ioo (0 : ℝ) c, (banks p x .left).run t = d.embed (realPt (1 + d.foot)) →
      BackAt p x d .left E (banks p x .left) t (d.embed (realPt d.foot))

/-- **`CopyRid` without the copy of the foot.** -/
def CopyLap : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ C, Rig (dual p.K) C → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x .left).run c = d.lap.start → ∀ t ∈ Ioo (0 : ℝ) c, ∀ y ∈ Ico 0 (1 + d.foot),
    (banks p x .left).run t = d.embed (realPt y) → Rid C p x .left (banks p x .left) t

/-- **`CopyRid` at the copy of the foot.** -/
def CopyFoot : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ C, Rig (dual p.K) C → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x .left).run c = d.lap.start → ∀ t ∈ Ioo (0 : ℝ) c,
    (banks p x .left).run t = d.embed (realPt (1 + d.foot)) → Rid C p x .left (banks p x .left) t

/-- The two parts give `CopyRid`. -/
theorem copyRid_of_parts (h1 : CopyLap) (h2 : CopyFoot) : CopyRid := by
  intro p hp hc C hC S hS
  filter_upwards [h1 p hp hc C hC S hS, h2 p hp hc C hC S hS] with x a1 a2 q1 q2 d q3 c hc' e t ht y hy h
  rcases hy.2.lt_or_eq with h3 | rfl
  · exact a1 q1 q2 d q3 c hc' e t ht y ⟨hy.1, h3⟩ h
  · exact a2 q1 q2 d q3 c hc' e t ht h

end IGBlueprint.Lib.N72_8Fin
