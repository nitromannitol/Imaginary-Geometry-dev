import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S40ProgramsData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Switches
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.ContourCells

/-! Copies from `IGBlueprint/SectorGaps.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def sectorField (p : Seed) (h : WPField p.r) :=
  (lowerWall p h.rep).sequence.groundField p h.rep

def sectorWalls (p : Seed) (h : PlaneField) : Walls :=
  ((lowerWall p h).sequence,(upperWall p h).sequence)

def wallLines (p : Seed) (d : Walls) :=
  (sheets p (π/2) d.1 0, sheets p (3*π/2) d.2 0)

def Lens.occupied (l : Lens) (p : Seed) (d : Walls) :=
  let b := wallLines p d
  l.incident b.1 b.2 ∧ l.calibrated b.1 b.2

def sectorInterior (p : Seed) (d : Walls) :=
  let b := wallLines p d
  b.1.gapRegion b.2

def sectorClosed (p : Seed) (d : Walls) :=
  let b := wallLines p d
  closure b.1.above ∩ closure b.2.below

def atBothEnds (Z : Set ℂ) :=
  (∀ b : ℝ, ∃ z ∈ Z, z.re < b) ∧ (∀ b : ℝ, ∃ z ∈ Z, b < z.re)

def sectorShape (K : ℝ) (p : Seed) (d : Walls) :=
  let b := wallLines p d
  let G := sectorInterior p d
  let Z := range b.1.pos ∩ range b.2.pos
  b.1.line ∧ b.2.line ∧ G.Nonempty ∧ InjOn Complex.exp G ∧
  (∀ U, IsComp G U → ∃ l : Lens, l.occupied p d ∧ l.scaled ∧ points l.dom = U) ∧
  (8 ≤ K → Z = ∅ ∧ IsConnected G) ∧
  (K < 8 → atBothEnds Z ∧ ∀ U, IsComp G U → IsCompact (closure U))

end IGBlueprint

end

end
