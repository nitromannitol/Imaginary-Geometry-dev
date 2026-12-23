import IGBlueprint.OccupiedStrip
import IGBlueprint.S42OccupiedData

/-! # Words of the band order of node 46.1, the lens and the chord of its chart -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- The lens of the occupied strip of a field. -/
def stripLens (p : Seed) (h : PlaneField) : Lens := occupiedStrip p (sectorWalls p h)

/-- The chord in the half plane of the lens chart. -/
def chartChord (K : ℝ) (p : Seed) (h : PlaneField) : Curve :=
  graphPath K (criticalPair K)
    (signedIn (dual K) (shift ((stripLens p h).field p 0 h) (π * chi (dual K))))

end IGBlueprint.Lib.N46_1
