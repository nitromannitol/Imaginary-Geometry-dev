import IGBlueprint.Lib.N34_4PhysDefs

/-! The continuity of a reader of node 34.4, needed to read a slot by a measurable code. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib

/-- The reader is continuous on the half disk of radius four for every obstacle. -/
def Cont44 (F : Policy44) : Prop :=
  ∀ (i : ℕ) (K : Set ℂ) (tip : ℂ), ContinuousOn (F i K tip) (halfDisk 4)

end IGBlueprint.Lib.N34_4
