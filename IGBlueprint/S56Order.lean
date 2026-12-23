import IGBlueprint.S56OrderData
import IGBlueprint.Lib.N56_2Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 56.2. The old index is i, the next one j. A visit from an
unrelated access on the other side is excluded. -/
theorem n56_2 (K : ℝ) (p : Seed) (hK : narrow K) (hp : p.sector K)
    (hr : p.r ∈ Ioo (period p.q/2) (2*lam K)) :
    ∀ᵐ h ∂wpField p.r, orderedBands p (sectorWalls p h.rep) (lowStrip K p h.rep) := by
  exact Lib.N56_2Fin.n56_2 K p hK hp hr

end IGBlueprint
