import IGBlueprint.Lib.N11_4Rdm2Wish

/-!
# Order of the accesses between two flanks (11.4): the statement

`IsBetween` and `AccessOrder`, WORD FOR WORD as in `IGBlueprint/Lib/N11_4AccessOrder.lean` of `origin/team/c6` (57584a2b), in the same name space.
That module is not in the common tree; when it is installed, this file is replaced by an import of it.
-/

noncomputable section

namespace IGBlueprint.Lib.N11_4

open Set Filter Topology
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2

/-- `U` is the region between the flanks `c`: the left one is on the left. -/
structure IsBetween (c : Side → Curve) (U : Set Sph) : Prop where
  chord : ∀ s, halfChord (c s)
  simple : ∀ s, (c s).Simple
  wall : ∀ s, (c s).trace \ half ⊆ closure s.physicalRay
  apart : (c .left).trace ∩ (c .right).trace ∩ half = ∅
  comp : IsComp (half \ ⋃ s, (c s).trace) U
  adjacent : ∀ s, (c s).trace ⊆ closure U
  sides : ∀ u ∈ U, ∀ s t : Side, s ≠ t → ∃ q ∈ t.physicalRay, JoinedIn (closure half \ (c s).trace) u q

/-- **The accesses keep their order.** -/
def AccessOrder : Prop :=
  ∀ (a b : ChordData) (c d : Side → Curve) (U V K : Set Sph) (e g : Sph) (Z : Region),
    a.good → b.good → IsOpen Z →
    (e = pt 0 ∧ g = pole) ∨ (e = pole ∧ g = pt 0) →
    IsBetween c U → IsBetween d V →
    IsCompact K → K ⊆ U ∪ {e} → K ⊆ V ∪ {e} →
    a.region = U \ K → b.region = V \ K → a.goal = g → b.goal = g →
    (∀ s, OrderedMatch Z (c s) (d s)) → InOrder a b Z

end IGBlueprint.Lib.N11_4
