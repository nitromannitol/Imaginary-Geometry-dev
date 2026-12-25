import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.RadialCover

/-! Copies from `IGBlueprint/S59SideData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def Candidate.outward (d : Candidate) := exchange ∘ d.frame

def Candidate.root (d : Candidate) := (value (d.outward (pt 0))).re

def Candidate.front (d : Candidate) (K : ℝ) (w : Word) (g : HField) (s : Side) :=
  let L := d.slit K w g
  (d.walks K w g s).map (d.outward ∘ L.state.chart)

def Candidate.stem (d : Candidate) (K : ℝ) (w : Word) (g : HField) :=
  (d.slit K w g).state.past.map d.outward

def Candidate.direction (d : Candidate) (z : Sph) : Side :=
  if (value z).re < d.root then .left else .right

end IGBlueprint

end

end
