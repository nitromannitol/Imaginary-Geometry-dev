import IGBlueprint.Lib.N27_1WallAE
import IGBlueprint.Lib.N27_1TubeIndex

/-! Node 27.1 (board draft, igc-c2): **wall-set membership from tube-chart secant data.**
`WallAE.ae_mem_wallSet` needs the terminal index `e.select 0 1` of `Passage.ray`, besides range
and landing. `TubeIndex.wall_terminalIndex_of_tube` reads that index from a tube chart. So, under
the wall law, membership in `wallSet k e J` holds almost surely once the decoded event gives
range, landing and the tube data (`ae_mem_wallSet_of_tube`). The tube data are:
* chordal positions `c u` in `H` landing at `x'`;
* a lift `Δ` of the divided-difference argument tending to `2π·e.select (-1) 1`, the contact
  turn of the corridor at the target forced by `matched` (F06: `l = s`);
* the carried secants of `Passage.ray` tending to the chordal secant plus `Δ` plus
  `e.select 1 0` turns (F06's calibration of the exterior log map, the Loewner part). -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

namespace WallTube

open TubeIndex

/-- **Wall-set membership from range, landing and the tube data.** -/
theorem ae_mem_wallSet_of_tube (h22 : H22) (h23 : H23) {k : ℝ} (hk : flowing k) (e : Side)
    (J : Set ℝ) :
    ∀ᵐ y ∂wallLaw k e, ∀ x ∈ J, |x| < 2 →
      Ray.rangeAt hWin Complex.I y.1 ⊆ Metric.ball 0 2 →
      Ray.lands hWin Complex.I y.1 (realPt x) →
      ∀ (x' : ℝ) (c : ℝ → ℂ) (Δ : ℝ → ℝ),
      Tendsto (Passage.ray hWin Complex.I y.1 k 0).pos
        (late (Passage.ray hWin Complex.I y.1 k 0).I) (𝓝 (x : ℂ)) →
      (∀ᶠ u in late (Passage.ray hWin Complex.I y.1 k 0).I,
        (Passage.ray hWin Complex.I y.1 k 0).pos u ∈ IGBlueprint.H ∧ c u ∈ IGBlueprint.H) →
      Tendsto Δ (late (Passage.ray hWin Complex.I y.1 k 0).I)
        (𝓝 ((e.select (-1 : ℤ) 1 : ℤ) * fullTurn)) →
      (∀ᶠ u in late (Passage.ray hWin Complex.I y.1 k 0).I, ∃ n : ℤ,
        ((x : ℂ) - (Passage.ray hWin Complex.I y.1 k 0).pos u).arg =
          ((x' : ℂ) - c u).arg + Δ u + n * fullTurn) →
      (∀ᶠ u in late (Passage.ray hWin Complex.I y.1 k 0).I,
        Tendsto ((Passage.ray hWin Complex.I y.1 k 0).arg u)
          (late (Passage.ray hWin Complex.I y.1 k 0).I)
          (𝓝 (((x' : ℂ) - c u).arg + Δ u + (e.select (1 : ℤ) 0 : ℤ) * fullTurn))) →
      y ∈ wallSet k e J := by
  filter_upwards [WallAE.ae_mem_wallSet h22 h23 hk e J] with y hy x hx hx2 hR hl x' c Δ hpos hH
    hΔ hlift harg
  exact hy x hx hx2 hR hl (wall_terminalIndex_of_tube e hpos hH hΔ hlift harg)

end WallTube

end IGBlueprint.Lib.N27_1
