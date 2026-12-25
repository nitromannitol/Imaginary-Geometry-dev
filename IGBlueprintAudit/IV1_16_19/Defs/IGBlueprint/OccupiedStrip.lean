import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.RegularStarts
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Inward
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S31WindingData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S42OccupiedData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S44OrderData

/-! Copies from `IGBlueprint/OccupiedStrip.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def occupiedStrip (p : Seed) (d : Walls) :=
  Classical.epsilon fun l : Lens => l.occupied p d ∧ l.scaled

def highStrip (K : ℝ) (p : Seed) (h : PlaneField) :=
  (occupiedStrip p (sectorWalls p h)).gapChord K p h

def highChordKernel (K : ℝ) (p : Seed) (d : Walls) (J : Measure PlaneField) :=
  let l := occupiedStrip p d
  let k := dual K
  let g := fun h => signedIn k (shift (l.field p 0 h) (π*chi k))
  l.occupied p d ∧ l.scaled ∧ points l.dom = sectorInterior p d ∧
    HasLawOn J (fun h => (graphPath K (criticalPair K) (g h),g h))
      (paired K (criticalPair K)) ∧
    (∀ᵐ h ∂J, highStrip K p h = l.gapChord K p h ∧
      (highStrip K p h).trace = packedSector p d)

end IGBlueprint

end

end
