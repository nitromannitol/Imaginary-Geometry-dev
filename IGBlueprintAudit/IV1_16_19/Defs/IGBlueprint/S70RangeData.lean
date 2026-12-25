import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S69CopiesData

/-! Copies from `IGBlueprint/S70RangeData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def lowProgramRange (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) :=
  ∀ᵐ g ∂w.field K,
    ∃ B, lowRead D K w u g B ∧
    let W := fun p => (B p).map (coverDisk u)
    let X := radialPath K w u g
    X.trace = D.ranges W ∧
    (fullLift K w u g).trace =
      closure (⋃ p ∈ HitProgram.dictionary D,
        ⋃ (_ : D.reached (W p) p.tests), (B p).trace)

end IGBlueprint

end

end
