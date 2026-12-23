import IGBlueprint.Lib.N72_5FinDefs
import IGBlueprint.S42OccupiedData

/-!
# Node 72.6: the statement in the wording of the shared main

Names of `N72_3FinText` (`banks`, `shape`, `ConeCollision`, `record`, `oriented`, `markedLaw`) and of `N72_5FinDefs` (`WalkTests`, `Full`, `OldLap`). Written again here,
word for word after `S72ConeData` and `S72CollisionData` of the shared main: `cellField`, `componentLaw`, `glued`, `joinsAt`, `CriticalComponentLaw`.
`clockwiseSum`, `coverHeight`, `realMark`, `cellGenuine`, `criticalPair`, `criticalDisk`, `RoundCell.grounded`, `BankPair.fits` have the same text in both trees.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Lib.N72_3Fin (markedWord markedLaw shape banks ConeCollision collisionTime oriented reflected reverseDriver)
export IGBlueprint.Lib.N72_5Fin (WalkTests Full OldLap)

/-! ### From `S72ConeData` -/

/-- Their `ConeProfile.cellField`. -/
def cellField (p : ConeProfile) (d : RoundCell) (x : DiskPair) :=
  let F := coneProjection ∘ d.f ∘ exchange
  pullAdd hWin (localCoord F) (fun y =>
    let z := localCoord (d.f ∘ exchange) y
    let L := coverTurn z;
    -chi p.K*(d.arg (localCoord exchange y) + L.im + π/2 - 2*z.arg - 2*y.arg) +
      p.circular.strength p.K*L.im - p.b*L.re) x.2

/-- Their `ConeProfile.componentLaw`. -/
def componentLaw (p : ConeProfile) (Z : BankPair) (J : Measure DiskPair) :=
  ∃ d : Chamber → RoundCell,
    let field := fun C x => cellField p (d C) x
    (∀ C ∈ Z.disks, Z.fits C (d C).f ∧ (d C).grounded Z ∧
      (∀ y ∈ ConeProfile.cellGenuine (d C), ∀ t : ℝ,
        (d C).f (realPt y) = realPt t → ¬p.realMark t →
          (d C).b.value y = p.coverHeight t-chi (dual p.K)*(d C).arg y) ∧
      (ConeProfile.cellGenuine (d C) = ∅ → criticalDisk p.K (d C)) ∧
      HasLawOn J (fun x =>
        ((C.piece (p.lift x)).map (exchange ∘ InverseOn (d C).f (closure half)),field C x))
        (paired p.K ((d C).b.innerWord p.K)) ∧
      ∀ᵐ x ∂J, C.piece (p.lift x) =
        (graphPath p.K ((d C).b.innerWord p.K) (field C x)).map ((d C).f ∘ exchange)) ∧
    iIndepFun (fun C : Z.disks => fun x =>
      ((C.val.piece (p.lift x)).map (exchange ∘ InverseOn (d C.val).f (closure half)),
        field C.val x)) J

/-! ### From `S72CollisionData` -/

/-- Their `ConeCollision.glued`. -/
def glued (d : ConeCollision) (p : ConeProfile) (x : DiskPair) :=
  let Z := banks p x
  let X := p.lift x
  let q := d.embed (realPt d.foot)
  let A := (d.walls .right).map d.embed
  let O := (d.walls .left).map d.embed
  A.start = pt 0 ∧ O.start = pt 0 ∧ A.finish = q ∧
    O.finish = d.lap.start ∧ O.finish = (d.old .left).start ∧
    Z .right = A.join ((d.lap.between q d.lap.finish).join d.remainder) ∧
    Z .left = O.join (d.old .left) ∧
    q ∈ d.lap.trace \ (d.old .left).trace ∧ coneProjection q ∈ disc ∧
    InjOn coneProjection Z.occupied ∧ ∀ s, BackwardsOn X (Z s)

/-- Their `ConeCollision.joinsAt`. -/
def joinsAt (p : ConeProfile) (x : DiskPair) (C : Chamber) :=
  let A := p.lift x
  C ∈ (banks p x).disks ∧ ∃ t ∈ C.inside A,
    (A.part 0 t).map coneProjection = x.1.arc (collisionTime p x)

/-- Their `ConeCollision.CriticalComponentLaw`. -/
def CriticalComponentLaw (p : ConeProfile) (Z : BankPair) (C : Chamber)
    (f : RoundCell) (J : Measure DiskPair) :=
  Z.fits C f.f ∧ criticalDisk p.K f ∧
    HasLawOn J (fun x =>
      ((C.piece (p.lift x)).map (exchange ∘ InverseOn f.f (closure half)),cellField p f x))
      (paired p.K (criticalPair p.K))

/-- The first half. -/
def First (p : ConeProfile) : Prop :=
  ∀ T : WalkTests, Full (dual p.K) T → ∀ᵐ x ∂markedLaw p,
    shape p x (banks p x) ∧ (∃! C, joinsAt p x C) ∧
    oriented p x fun q y => ∃ d : ConeCollision, d.record q y ∧ OldLap d T q y ∧
      glued d q y ∧ joinsAt q y d.disk ∧ ∀ C, joinsAt q y C → C = d.disk

/-- The second half. -/
def Second (p : ConeProfile) : Prop :=
  Conditional (markedLaw p) (banks p) id
    (fun Z J => componentLaw p Z J ∧
      ∀ᵐ x ∂J, ∀ B, joinsAt p x B → ∀ C ∈ Z.disks,
        B.prior C (p.lift x) → ∃ f : RoundCell, CriticalComponentLaw p Z C f J)

/-- **72.6** in the wording of the shared main. -/
def Statement : Prop := ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → p.c < avoid p.K → First p ∧ Second p

end IGBlueprint.Lib.N72_6Fin
