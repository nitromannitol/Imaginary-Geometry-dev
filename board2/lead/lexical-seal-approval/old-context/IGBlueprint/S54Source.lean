import IGBlueprint.S52Dimension
import IGBlueprint.S38Circle
import IGBlueprint.SectorGaps

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def sourceMax (k r : ℝ) := ⌈2*lp k / r⌉₊

/-- 54.2. The upper bound counts the gaps between extreme
copies. In the integral case one further copy is already
excluded by the strict contact test. -/
theorem n54_2 (k r μ : ℝ) (hk : flowing k) (hr : r ∈ Ioo 0 (2*lp k)) :
    ∀ᵐ a ∂wpLaw k (r/lam k-2) μ, planeMultiplicity a (sourceMax k r) := by
  sorry

def mixedContact (p : Seed) (d : Walls) :=
  let b := wallLines p d
  let M := sourceMax p.q p.r
  (range b.2.pos ∩ deck M '' range b.1.pos).Nonempty

/-- 54.3. The angular heights are P/4 and 3P/4, and deck
translation of the first adds M r. -/
theorem n54_3 (p : Seed) (hk : flowing p.q) (hp : p.good)
    (hr : p.r ∈ Ioo (period p.q/2) (2*lp p.q))
    (hm : sourceMax p.q p.r * p.r - period p.q/2 < 2*lp p.q) :
    ∀ᵐ h ∂wpField p.r, mixedContact p (sectorWalls p h.rep) := by
  sorry

end IGBlueprint
