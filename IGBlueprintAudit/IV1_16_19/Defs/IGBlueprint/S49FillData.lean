import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.FusionCells

/-! Copies from `IGBlueprint/S49FillData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def jordanFilling (K : ℝ) (w : Word) (G : HGraph) :=
  FillingGraph K w G ∧
  ∀ (U : Window) (a b : Sph) (f : SphereMap),
    Bornology.IsBounded (points U) → StripChart f (onSphere U) a b →
      physicalFilling K w G f U

end IGBlueprint

end

end
