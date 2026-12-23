import IGBlueprint.SectorGaps
import IGBlueprint.BoundaryTips

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def rationalAngles := strictAngles ∩ range (fun q : ℚ => (q : ℝ))

def criticalPair (K : ℝ) := Word.adjacent (crit K) (crit K)

def criticalStage (K : ℝ) : HField → Stage :=
  Classical.epsilon fun G : HField → Stage =>
    Measurable G ∧ ∀ᵐ a ∂coupled K (criticalPair K), G a.2 = a.1

def Lens.gapChord (l : Lens) (K : ℝ) (p : Seed) (h : PlaneField) :=
  let k := dual K
  let shifted := shift (l.field p 0 h) (π * chi k)
  let g := signedIn k shifted
  (graphPath K (criticalPair K) g).map (l.chart ∘ exchange)

def packedSector (p : Seed) (d : Walls) : Region :=
  insert (pt (-1)) (insert (pt 1) (packed '' sectorClosed p d))

def gapRanges (K : ℝ) (p : Seed) (h : PlaneField) : Region :=
  closure (insert (pt (-1)) (insert (pt 1)
    {z | ∃ l : Lens, l.occupied p (sectorWalls p h) ∧ l.scaled ∧
      z ∈ (l.gapChord K p h).trace}))

def strictRanges (D : PlaneDictionary) (p : Seed) (h : PlaneField) : Region :=
  closure {z | ∃ u, D.offers rationalAngles u ∧ z ∈ (u.line p h).packedLine.trace}

def strictPhysical (D : PlaneDictionary) (p : Seed) (h : PlaneField) : Region :=
  closure {z | ∃ u, D.offers rationalAngles u ∧ z ∈ (u.run p h).e.path.trace}

end IGBlueprint
