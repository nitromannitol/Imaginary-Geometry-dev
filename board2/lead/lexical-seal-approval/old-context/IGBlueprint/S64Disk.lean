import IGBlueprint.Joining

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Fusion

def p (d : Fusion) :=
  let A := d.newPart .right
  A.run (sSup (A.inRegion (d.newPart .left).trace))

def y (d : Fusion) := (d.retained.through d.Z.trace).finish

def betweenJoins (d : Fusion) (C : Chamber) :=
  C ∈ d.joined.disks ∧ C.enter = d.y ∧ C.leave = d.p
def J (d : Fusion) := Classical.epsilon d.betweenJoins

def inheritedOld (d : Fusion) (C : Chamber) :=
  let P := coverDisk d.u
  let B := C.image P
  C ∈ d.oldBanks.disks ∧ C.piece d.X = C.piece d.old ∧
  ∃ c ∈ radialComparisons d.K d.w d.u, d.before c ∧
    let W := c.banks d.K d.w d.u d.g
    let X := c.cut d.K d.w d.u d.g
    B ∈ W.disks ∧ (C.piece d.X).map P = B.piece X ∧
    ∃ R : RoundCell, R.valid d.K d.w d.u W B ∧ R.drawn d.K d.u B X d.g

def inheritedInside (d : Fusion) (C : Chamber) :=
  let w := d.side.rootWord d.K
  let h := rootSigned d.K 0 d.unsigned
  ∃ B ∈ d.intrinsic.disks,
    C = B.image d.inclusion ∧ C.piece d.X = (B.piece d.Y).map d.inclusion ∧
    ∃ R : RoundCell, R.coverValid d.K w Complex.I d.intrinsic B ∧
      criticalDisk d.K R ∧ R.tracesGap d.K Complex.I B d.Y h

def oneJoin (d : Fusion) :=
  let A := d.newPart .right
  let O := d.newPart .left
  d.rMinus ∉ d.Z.trace ∧ d.q ∉ d.Z.trace ∧
  d.p ∈ A.trace ∩ O.trace ∧
  (∀ x ∈ A.trace ∩ O.trace, A.precedes x d.p) ∧
  d.y ∈ d.retained.trace ∩ d.Z.trace ∧ d.y ≠ d.q ∧
  (∃! C, d.betweenJoins C) ∧
  (∀ s, BackwardsOn d.X (d.joined s)) ∧
  ∀ C ∈ d.joined.disks,
    (C = d.J ↔ ¬ d.inheritedInside C ∧ ¬ d.inheritedOld C) ∧
    (C ≠ d.J → d.inheritedOld C ∨ d.inheritedInside C)

def rootedPast (d : Fusion) :=
  let F := coverIn d.u
  let V := d.changed
  let X := d.block.byLabel d.u
  let E := d.cell \ F '' V.rim
  X.trace ∩ E = (F '' V.occupied) ∩ E ∧
  InjOn F (interior V.closed) ∧
  InjOn F (interior d.joined.closed) ∧
  InjOn F d.joined.occupied ∧
  Disjoint (F '' d.joined.occupied) (F '' d.joined.rim) ∧
  ∀ C ∈ d.joined.disks,
    IsComp (half \ F '' d.joined.rim) (F '' C.U) ∧
    ∀ B ∈ d.joined.disks, C ≠ B → Disjoint (F '' C.U) (F '' B.U)

end Fusion

/-- 64.6. The two tests defining p and y are in the cover.
The actual gap graph includes the old or rooted field. -/
theorem n64_6 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).oneJoin := by
  sorry

/-- 64.7. The matching separating arc turns back toward the
terminal visit, unlike the retained part of the final frontier. -/
theorem n64_7 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).rootedPast := by
  sorry

end IGBlueprint
