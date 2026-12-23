import IGBlueprint.S54SourceData
import IGBlueprint.SectorGaps

/-! The statement of node 54.3 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 54.3. -/
abbrev n54_3 : Prop :=
  ∀ (p : Seed) (hk : flowing p.q) (hp : p.good)
    (hr : p.r ∈ Ioo (period p.q/2) (2*lp p.q))
    (hm : sourceMax p.q p.r * p.r - period p.q/2 < 2*lp p.q),
    ∀ᵐ h ∂wpField p.r, mixedContact p (sectorWalls p h.rep)

end IGBlueprint.Lib.Stm
