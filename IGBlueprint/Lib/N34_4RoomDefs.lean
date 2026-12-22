import IGBlueprint.S34Cells
import IGBlueprint.S34CellsData
import IGBlueprint.S28Graph
import IGBlueprint.S29Banks
import IGBlueprint.S29Cones
import IGBlueprint.S31Winding
import IGBlueprint.S32Contour
import IGBlueprint.Lib.N29_2B
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N34_4CofinalGeom

/-! Shared definitions of 34.4 bandRooms: the room word of RootCheck.lean and the lines of a cell.
The word `CofinalBanks` is the one of `N34_4CofinalGeom`. `CellLines` (one wall above the other)
is not the word `WallLines` of `N34_4_MarkedLens` (simple packed curves with one contact order). -/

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

/-- The two walls of a cell: proper simple lines, the second weakly above the first and weakly
below its deck translate. -/
def CellLines (k : ℝ) (d : Walls) (e : Side) :=
  let b := incidentPair k d e
  b.1.line ∧ b.2.line ∧ N29_1.Above b.1.pos b.2.pos ∧
    N29_1.Above b.2.pos (N29_5.deckLine b.1 1)

end IGBlueprint.Lib.N34_4
