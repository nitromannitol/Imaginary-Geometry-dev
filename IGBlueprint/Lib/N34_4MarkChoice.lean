import IGBlueprint.Lib.N34_4MarkDefs
import IGBlueprint.Lib.N34_4ChartSide

/-! Node 34.4: the lens of the first ray at the mark, and the side of the chord in it. -/

set_option autoImplicit false
noncomputable section
open Set
open scoped Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint
open IGBlueprint.Lib.N34_3 (fp)

/-- The lens of the first ray which contains the mark. -/
def markLens (k : ℝ) (m : ℂ) (a : Ray) : Lens :=
  Classical.epsilon fun f : Lens => f.based (fp k) (π/2) a ∧ f.scaled ∧ m ∈ f.physical

/-- The preimage of `m` in the chart of the lens is on the left side of the chord. -/
def Above (f : Lens) (c : Curve) (m : ℂ) : Prop :=
  ∃ ζ ∈ H, f.project ζ = m ∧ Reaches c ζ

end IGBlueprint.Lib.N34_4
