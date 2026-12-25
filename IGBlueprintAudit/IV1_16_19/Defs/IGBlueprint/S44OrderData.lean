import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.HighOrder

/-! Copies from `IGBlueprint/S44OrderData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def highConclusion (K : ℝ) (w : Word) (U : Window) (f : SphereMap) :=
  highOrder K w (highFill K w) ∧
    (∀ G, highOrder K w G → G =ᵐ[w.field K] highFill K w) ∧
    realizesHigh K w U f ∧ reverseHigh K w U f

def highProjections (K : ℝ) (w : Word) (U : Window) (f : SphereMap) :=
  let G := highFill K w
  let P := w.field K
  physicalFilling K w G f U ∧
    (∀ᵐ h ∂P, (G h).times pole = {1}) ∧
    (∀ v ∈ closure half, ∀ᵐ h ∂P, (G h).projectsTo half v (targetBranch K w v h)) ∧
    (w.filling K → G =ᵐ[P] graphPath K w ∧ filledTargets K w)

end IGBlueprint

end

end
