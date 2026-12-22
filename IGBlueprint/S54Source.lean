import IGBlueprint.S54SourceData
import IGBlueprint.SectorGaps
import IGBlueprint.Lib.N54_2Fin
import IGBlueprint.Lib.N54_3Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 54.2. The upper bound counts the gaps between extreme
copies. In the integral case one further copy is already
excluded by the strict contact test. -/
theorem n54_2 (k r μ : ℝ) (hk : flowing k) (hr : r ∈ Ioo 0 (2*lp k)) :
    ∀ᵐ a ∂wpLaw k (r/lam k-2) μ, planeMultiplicity a (sourceMax k r) := by
  exact Lib.N54_2Fin.n54_2 k r μ hk hr

/-- 54.3. The angular heights are P/4 and 3P/4, and deck
translation of the first adds M r. -/
theorem n54_3 (p : Seed) (hk : flowing p.q) (hp : p.good)
    (hr : p.r ∈ Ioo (period p.q/2) (2*lp p.q))
    (hm : sourceMax p.q p.r * p.r - period p.q/2 < 2*lp p.q) :
    ∀ᵐ h ∂wpField p.r, mixedContact p (sectorWalls p h.rep) := by
  exact Lib.N54_3Fin.n54_3 p hk hp hr hm

end IGBlueprint
