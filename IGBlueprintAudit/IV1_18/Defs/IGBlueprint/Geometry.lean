import IGBlueprintAudit.IV1_18.Defs.IGBlueprint.Curves

/-! Copies from `IGBlueprint/Geometry.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

abbrev SphereMap := Sph → Sph

def dilation (a : ℝ) : SphereMap := atInfinity (fun z => a * z)

def mirror : SphereMap := atInfinity (fun z => - (star z))
def invert : SphereMap := fun x =>
  x.elim (pt 0) (fun z => if z = 0 then pole else pt z⁻¹)
def exchange : SphereMap := dilation (-1) ∘ invert
def antiExchange : SphereMap := mirror ∘ exchange

inductive Side | left | right
deriving Inhabited, DecidableEq

namespace Side

def select {α : Type} (s : Side) (l r : α) := if s = left then l else r

end Side

end IGBlueprint

end

end
