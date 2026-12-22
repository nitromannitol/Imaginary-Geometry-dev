import IGBlueprint.Lenses

/-! # Node 29.5: the interfaces of the four plane-geometry pieces (tasks/29.5/RootCheck.lean). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_5

/-- Three deterministic logarithmic lines: `c` is the next deck copy of `a`, `b` lies between
them and shares no arc with `a` after projection. -/
def StripData (a b c : Passage) : Prop :=
  a.line ∧ b.line ∧ c.line ∧ c.pos = deck 1 ∘ a.pos ∧ a.between b c ∧
    ¬ (a.project 0).sharedAny (b.project 0)

/-- The common points of the two packed outer walls. -/
def Pins (a c : Passage) := a.packedLine.trace ∩ c.packedLine.trace

/-- The three packed lines are simple and visit the pins in one order. -/
def OrderedPins (a b c : Passage) : Prop :=
  a.packedLine.Simple ∧ b.packedLine.Simple ∧ c.packedLine.Simple ∧
  ∀ x ∈ Pins a c, ∀ y ∈ Pins a c, a.packedLine.precedes x y →
    c.packedLine.precedes x y ∧ b.packedLine.precedes x y

/-- A component of the open gap with its two ordered ends. -/
def Cell (a c : Passage) (U : Set ℂ) (x y : Sph) : Prop :=
  IsComp (a.gapRegion c) U ∧ JordanDisk (packed '' U) ∧
    x ≠ y ∧ a.packedLine.precedes x y ∧ c.packedLine.precedes x y ∧
    Disjoint (a.packedLine.between x y).openTrace c.packedLine.trace ∧
    Disjoint (c.packedLine.between x y).openTrace a.packedLine.trace ∧
    frontier (packed '' U) =
      (a.packedLine.between x y).trace ∪ (c.packedLine.between x y).trace

end IGBlueprint.Lib.N29_5
