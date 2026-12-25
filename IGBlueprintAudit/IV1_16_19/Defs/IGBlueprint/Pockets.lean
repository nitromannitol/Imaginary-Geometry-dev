import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Couplings

/-! Copies from `IGBlueprint/Pockets.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def Curve.precedes (c : Curve) (x y : Sph) : Prop :=
  x ∈ c.trace ∧ y ∈ c.trace ∧ c.firstTime {x} ≤ c.firstTime {y}

def Curve.between (c : Curve) (x y : Sph) : Curve :=
  c.part (c.firstTime {x}) (c.firstTime {y})

def Curve.initialAgreement (c d : Curve) : Prop :=
  ∃ b, Curve.Nontrivial b ∧ b.Prefix c ∧ b.Prefix d

end IGBlueprint

end

end
