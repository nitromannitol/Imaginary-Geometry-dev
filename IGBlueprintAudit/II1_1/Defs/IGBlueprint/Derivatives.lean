import IGBlueprintAudit.II1_1.Defs.IGBlueprint.Chordal

/-! Copies from `IGBlueprint/Derivatives.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def changeEnds (c : Curve) := c.rev.map exchange
def reverseLaw (μ : Measure Curve) := μ.map changeEnds

def Word.checkSide (w : Word) (s : Side) : Marks :=
  (0, w.total s) :: (((w.atSide s).filter (fun m => m.1 ≠ 0)).reverse.map
    (fun m => (-(m.1)⁻¹, -m.2)))

def Word.check (w : Word) : Word := ⟨w.checkSide .right, w.checkSide .left⟩

def Word.atMostOne (w : Word) : Prop := ∀ s, (w.sites s \ {0}).Subsingleton

end IGBlueprint

end

end
