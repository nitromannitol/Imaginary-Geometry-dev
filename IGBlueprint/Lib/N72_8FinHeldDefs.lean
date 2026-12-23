import IGBlueprint.Lib.N72_8FinRidDefs
import IGBlueprint.Lib.N72_8FinGorHelDefs

/-!
# Node 72.8: the parts in terms of `Held'`

The clauses 3 and 4 of 72.8 need of a bank that it rides at its inner times (`Rid`) and is seen at its real times (`SeenP`): this is `Held'`, for a fixed rigid carrier `C`.
Here are the parts of 72.8 with this clause.
* `GoStep'` (from G2 `GoOfRid` and `GoReal'` of `N72_8FinGorHelDefs`), `MirStep'`: not at the collision.
* At the increasing collision (`AtCur`): `SeamStep'` and `InnerStep'`, each split below.

Before the seam (`t < c`) a bank is in the image `d.embed` of the closed half-plane. The times are split by the point of the bank:
* B0 `InnerOpen`: in the image of the open half-plane; there the bank is `Seen`.
* B1 `LandRid`, B3 `CopyRid`: in the image of the real line; there the bank rides. `CopyRid` is the left bank on the copy of the lap at the critical weight, `LandRid` is the rest.
* `LandReal`: in the image of the real line, and itself a real point.
At the seam:
* B2 `FootRid`: the foot. B1 `StartRid`: the start of the lap above the critical weight. B3 `CritReal`: the start of the lap at the critical weight.
For the first clause of 72.8 only: B0' `InnerVisit`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T reflected reverseDriver)
open IGBlueprint.Lib.N72_5Fin (Reflects)
open IGBlueprint.Lib.N72_7Fin (Cur seam)
open IGBlueprint.Lib.N59_1Fin (Ahead)
open IGBlueprint.Lib.N62_8Fin (Sample)

/-- What `Held'` asks at one time: over the half-plane the curve rides, on the real line it is seen. -/
def Kept (C : Set Sample) (p : ConeProfile) (S : WalkTests) (x : DiskPair) (s : Side) (X : Curve) (t : ℝ) : Prop :=
  Rid C p x s X t ∧ ∀ y : ℝ, X.run t = realPt y → SeenP p S x s X t

/-- **The banks are held.** -/
def AllHeld (C : Set Sample) (p : ConeProfile) : Prop :=
  ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p, ∀ s, Held' C p S x s (banks p x s)

/-! ### Two curves -/

/-- `GoAt` with `Held'`. -/
def GoAt' (Q : Set Sph) : Prop := ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → ∀ C, Rig (dual p.K) C → ∃ S : WalkTests, Full (dual p.K) S ∧
  ∃ A : Set DiskPair, (∀ᵐ x ∂markedLaw p, x ∈ A) ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ (s : Side) (X Y : Curve), Held' C p S x s X → Held' C p S y s Y →
    ∀ U : Window, restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y) →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, X.part 0 t = Y.part 0 v → X.run t ∈ Q → coneProjection (X.run t) ∈ onSphere U → Ahead X Y t v

/-- The half for the points over the half-plane. -/
def GoInner' : Prop := GoAt' half

/-- **Two curves which are held go on together** (`GoStep` with `Held'`). -/
def GoStep' : Prop := GoAt' univ

/-! ### The mirror -/

/-- **A curve which rides, or is seen, in the reflected pair, does so in the pair** (not random). -/
def MirStep' : Prop := ∀ p, Fit p → Fit (reflected p) → ∀ C, Rig (dual p.K) C → ∃ C', Rig (dual p.K) C' ∧
  ∀ S : WalkTests, Full (dual p.K) S → ∃ S' : WalkTests, Full (dual p.K) S' ∧
    ∀ (x : DiskPair) (g : DiskField), Reflects p x g → ∀ (s : Side) (X : Curve), X.Simple → halfChord X → ∀ t ∈ Ioo (0 : ℝ) 1,
      (Rid C' (reflected p) (reverseDriver p x.1, g) s.opp (X.map mirror) t → Rid C p x s X t) ∧
        (SeenP (reflected p) S' (reverseDriver p x.1, g) s.opp (X.map mirror) t → SeenP p S x s X t)

/-! ### The increasing collision -/

/-- `Φ x d` holds almost surely at the increasing collision, for each current disk `d`. -/
def AtCur (p : ConeProfile) (S : WalkTests) (Φ : DiskPair → IGBlueprint.ConeCollision → Prop) : Prop := ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d → Φ x d

/-- **Each bank is kept where it joins the old side** (`SeamStep` with `Held'`). -/
def SeamStep' : Prop := ∀ p, Fit p → ∀ C, Rig (dual p.K) C → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x s).run t = seam d s → Kept C p S x s (banks p x s) t

/-- **Each bank is kept before it joins the old side** (`InnerStep` with `Held'`). -/
def InnerStep' : Prop := ∀ p, Fit p → ∀ C, Rig (dual p.K) C → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ t ∈ Ioo (0 : ℝ) c, Kept C p S x s (banks p x s) t

/-- **B0. Before the seam, off the walls' landings, each bank is seen.** -/
def InnerOpen : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ t ∈ Ioo (0 : ℝ) c, (banks p x s).run t ∈ d.embed '' half → Seen p S x s (banks p x s) t

/-- **B0'. Before the seam each bank follows its walk** (for the first clause of 72.8 only; the walk need not be clear). -/
def InnerVisit : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ t ∈ Ioo (0 : ℝ) c, Visit p S x s (banks p x s) t

/-- **B1. Each bank rides through its landings before the seam**; the copy of the lap at the critical weight is left out. -/
def LandRid : Prop := ∀ p, Fit p → ∀ C, Rig (dual p.K) C → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ t ∈ Ioo (0 : ℝ) c, ∀ y : ℝ, (banks p x s).run t = d.embed (realPt y) →
    ¬(p.c = crit p.K ∧ s = .left ∧ y ∈ Icc 0 (1 + d.foot)) → Rid C p x s (banks p x s) t

/-- **B1, the start of the lap above the critical weight.** The left bank rides there. -/
def StartRid : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ C, Rig (dual p.K) C → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start → Rid C p x .left (banks p x .left) t

/-- **B2. The right bank rides through the foot.** -/
def FootRid : Prop := ∀ p, Fit p → ∀ C, Rig (dual p.K) C → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t = d.embed (realPt d.foot) → Rid C p x .right (banks p x .right) t

/-- **B3 (a), (b). At the critical weight the left bank rides along the copy of the lap**, with the copy of the foot. -/
def CopyRid : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ C, Rig (dual p.K) C → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x .left).run c = d.lap.start → ∀ t ∈ Ioo (0 : ℝ) c, ∀ y ∈ Icc 0 (1 + d.foot),
    (banks p x .left).run t = d.embed (realPt y) → Rid C p x .left (banks p x .left) t

/-- **B3 (c). At the critical weight the left bank is seen at the start of the lap.** -/
def CritReal : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start → SeenP p S x .left (banks p x .left) t

/-- **The landings before the seam which are real points.** Each bank is seen there. -/
def LandReal : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ t ∈ Ioo (0 : ℝ) c, ∀ y z : ℝ, (banks p x s).run t = d.embed (realPt y) →
    (banks p x s).run t = realPt z → SeenP p S x s (banks p x s) t

/-- Each bank is held at one time if it is kept at all inner times. -/
theorem held_of_kept {C : Set Sample} {p : ConeProfile} {S : WalkTests} {x : DiskPair} {s : Side} {X : Curve} (h1 : X.Simple) (h2 : halfChord X)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, Kept C p S x s X t) : Held' C p S x s X :=
  ⟨h1, h2, fun t ht => (h t ht).1, fun t ht => (h t ht).2⟩

end IGBlueprint.Lib.N72_8Fin
