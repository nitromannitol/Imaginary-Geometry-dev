import IGBlueprint.Lib.N11_4Rdm2Wish

/-!
# Order of the accesses between two flanks (11.4, change 3 of `MiddleTrimAt`)

`AccessOrder` is a statement of plane topology and boundary behaviour of conformal maps; no walks,
labels or design objects.

Two chords `c s` from `0` to `∞`, one on each side, meet the boundary of the half plane on their own
ray only and do not meet inside; `U` lies between them.  `K` is a compact set which hangs in `U` from
one end `e`.  `a` charts `U \ K` with its goal at the other end `g`.  If `d`, `V`, `b` are of the same
kind with the same `K`, `e`, `g`, and `c s`, `d s` agree in order in the open set `Z`, then boundary
points seen in `Z` keep their order under the change of the chart.

Why it holds: `U` and `V` are Jordan domains, and going round the boundary of `U \ K` from `g` one
passes along one flank to `e`, round `K`, and back along the other; the same for `V`.  In `Z` the
flanks are the same sets, traversed in the same direction, with the domain on the same side, and near
a point of `K` in `Z` the two domains are equal.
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
