import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S32WallsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S33AreaData

/-! Copies from `IGBlueprint/ContourCells.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

abbrev Walls := Ray × Ray

def incidentPair (k : ℝ) (d : Walls) (e : Side) :=
  let p := Seed.flow k 0 0
  let A := sheets p (π/2) d.1
  let B := sheets p (-π/2) d.2
  e.select (A 0,B 1) (B 0,A 0)

namespace Lens

def atWalls (l : Lens) (k : ℝ) (d : Walls) (e : Side) :=
  let b := incidentPair k d e
  l.incident b.1 b.2 ∧ l.calibrated b.1 b.2

def window (l : Lens) (z : ℂ) := win ((fun x => x+z) '' l.physical)

def chartAt (l : Lens) (z : ℂ) : SphereMap := translate z ∘ expPacked ∘ l.chart

def unsigned (l : Lens) (k : ℝ) (z : ℂ) (h : PlaneField) :=
  l.field (.flow k 0 0) 0 (moveField ⊤ z 0 h)

def hits (l : Lens) (z : ℂ) (a : Curve) :=
  {s ∈ unitInterval | a.run s ∈ onSphere (l.window z)}

def block (l : Lens) (z : ℂ) (a : Curve) :=
  a.part (sInf (l.hits z a)) (sSup (l.hits z a))

def inCoordinates (l : Lens) (z : ℂ) (a : Curve) (b : Curve) :=
  b.start = pt 0 ∧ b.finish = pole ∧ b.trace = closure half ∧
  b.map (l.chartAt z) = l.block z a

def traversalOf (l : Lens) (z : ℂ) (a : Curve) :=
  Classical.epsilon (l.inCoordinates z a)

end Lens

end IGBlueprint

end

end
