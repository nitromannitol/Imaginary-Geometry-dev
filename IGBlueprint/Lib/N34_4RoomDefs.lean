import IGBlueprint.S34Cells
import IGBlueprint.S34CellsData
import IGBlueprint.S28Graph
import IGBlueprint.S29Banks
import IGBlueprint.S29Cones
import IGBlueprint.S31Winding
import IGBlueprint.S32Contour
import IGBlueprint.Lib.N29_2B
import IGBlueprint.Lib.N29_5Projection

/-! Shared definitions of 34.4 bandRooms: the two words of RootCheck.lean and the wall lines of
a cell. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib

def BandRooms (k : ℝ) (z : ℂ) (d : Walls) (c : Contour) (e : Side) :=
  let V := points (c.openSide z e)
  let b := incidentPair k d e
  BijOn (fun u => Complex.exp u + z) (b.1.gapRegion b.2) V ∧
    (∀ U, IsComp V U →
      ∃ l : Lens, l.atWalls k d e ∧ l.scaled ∧ points (l.window z) = U) ∧
    ∀ l : Lens, l.atWalls k d e →
      IsCompact (closure (points l.dom)) ∧
      ChordChart (l.chartAt z) (onSphere (l.window z))
        (translate z (expPacked l.entry)) (translate z (expPacked l.exit)) ∧
      IsComp V (points (l.window z))

def CofinalBanks (k : ℝ) (d : Walls) (e : Side) :=
  let b := incidentPair k d e
  ∀ t : ℝ, (∃ u < t, b.1.pos u ∈ range b.2.pos) ∧
    (∃ u > t, b.1.pos u ∈ range b.2.pos)

/-- The two walls of a cell: proper simple lines, the second weakly above the first and weakly
below its deck translate. -/
def WallLines (k : ℝ) (d : Walls) (e : Side) :=
  let b := incidentPair k d e
  b.1.line ∧ b.2.line ∧ N29_1.Above b.1.pos b.2.pos ∧
    N29_1.Above b.2.pos (N29_5.deckLine b.1 1)

end IGBlueprint.Lib.N34_4
