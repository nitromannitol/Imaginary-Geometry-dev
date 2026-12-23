import IGBlueprint.S54SourceData
import IGBlueprint.SectorGaps

/-! The statement of node 54.2 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 54.2. -/
abbrev n54_2 : Prop :=
  ∀ (k r μ : ℝ) (hk : flowing k) (hr : r ∈ Ioo 0 (2*lp k)),
    ∀ᵐ a ∂wpLaw k (r/lam k-2) μ, planeMultiplicity a (sourceMax k r)

end IGBlueprint.Lib.Stm
