import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S35FusionData

/-! Copies from `IGBlueprint/S35TargetsData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def targetBranch (K : ℝ) (w : Word) (y : Sph) (h : HField) :=
  if y = pt 0 then Curve.const (pt 0)
  else if y = pole then graphPath K w h
  else if y ∈ half then interiorTarget K w (value y) h
  else boundaryTarget K w (value y).re h

def boundaryGraph (K : ℝ) (w : Word) (e : ℝ) :=
  let a := w.retarget K e
  a.legal ∧ FieldGraph K a (graphPath K a) ∧
  HasLawOn (w.field K) (fun h => ((boundaryTarget K w e h).map (targetMap (-e)),
    targetField K e h)) (paired K a)

end IGBlueprint

end

end
