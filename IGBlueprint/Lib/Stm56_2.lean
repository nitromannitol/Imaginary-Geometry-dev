import IGBlueprint.S56OrderData

/-! The statement of node 56.2 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 56.2. -/
abbrev n56_2 : Prop :=
  ∀ (K : ℝ) (p : Seed) (hK : narrow K) (hp : p.sector K)
    (hr : p.r ∈ Ioo (period p.q/2) (2*lam K)),
    ∀ᵐ h ∂wpField p.r, orderedBands p (sectorWalls p h.rep) (lowStrip K p h.rep)

end IGBlueprint.Lib.Stm
