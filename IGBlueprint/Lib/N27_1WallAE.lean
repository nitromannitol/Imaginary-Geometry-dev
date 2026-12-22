import IGBlueprint.Lib.N27_1FreshClear
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1WallGap

/-! Node 27.1 (igc-c2): **the wall set without its freshness conjunct.**

`FreshClear.ae_fresh_wall` shows that freshness is almost surely implied by the range bound and
landing. So, almost surely under the wall law, the wall set is reached from:
* the range bound;
* landing at a real `x ∈ J` with `|x| < 2`;
* the terminal index `e.select 0 1` (equivalently the wall gap, `ray_wallGap_iff`).

The decoded event of the Part A route therefore needs no e2 condition. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace WallAE

/-- **Wall-set membership without e2.** -/
theorem ae_mem_wallSet (h22 : H22) (h23 : H23) {k : ℝ} (hk : flowing k) (e : Side) (J : Set ℝ) :
    ∀ᵐ y ∂wallLaw k e, ∀ x ∈ J, |x| < 2 →
      Ray.rangeAt hWin Complex.I y.1 ⊆ Metric.ball 0 2 →
      Ray.lands hWin Complex.I y.1 (realPt x) →
      (Passage.ray hWin Complex.I y.1 k 0).terminalIndex x (e.select (0 : ℤ) 1) →
      y ∈ wallSet k e J := by
  filter_upwards [FreshClear.ae_fresh_wall h22 h23 hk (e.sign * lam k)] with y hf x hx hx2 hR hl ht
  exact ⟨hR, hf hR x hx2 hl, x, hx, hx2, hl, (ray_wallGap_iff hk hWin Complex.I y.1 x e).2 ht⟩

end WallAE

end IGBlueprint.Lib.N27_1
