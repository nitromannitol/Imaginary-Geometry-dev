import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S49FillData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.HighSlit

/-! Copies from `IGBlueprint/S51BoundaryData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
abbrev BoundaryList := ℕ → Sph
abbrev BoundaryTree := ℕ → Curve

def BoundaryList.good (e : BoundaryList) :=
  range e ⊆ frontier half ∧ pole ∈ range e ∧ frontier half ⊆ closure (range e)

def boundaryTree (K : ℝ) (w : Word) (e : BoundaryList) (g : HField) : BoundaryTree :=
  fun i => targetBranch K w (e i) g

namespace BoundaryTree

def skeleton (T : BoundaryTree) := closure (frontier half ∪ ⋃ i, (T i).trace)
def face (T : BoundaryTree) (z : ℂ) := connectedComponentIn T.skeletonᶜ (pt z) ∩ half

def decodes (T : BoundaryTree) (d : Fusion) :=
  d.marked ∧ d.cell = T.face d.u ∧ d.past.trace ⊆ T.skeleton ∧
    ∀ A, Curve.StrictPrefix A d.past → ∃ i, A.Prefix (T i)

end BoundaryTree

end IGBlueprint

end

end
