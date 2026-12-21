import IGBlueprint.Lib.N27_1Reduce
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N27_1Transfer
import IGBlueprint.Lib.N27_1Gap
import IGBlueprint.Lib.N27_1Limsup
import IGBlueprint.Lib.N27_1Kernel
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Seq
import IGBlueprint.Lib.N27_1Decoder
import IGBlueprint.Lib.N27_1Levy
import IGBlueprint.Lib.N27_1Record
import IGBlueprint.Lib.N27_1Slice
import IGBlueprint.Lib.N27_1Bridge
import IGBlueprint.Lib.N27_1Freeze
import IGBlueprint.Lib.N27_1History
import IGBlueprint.Lib.N27_1Escape
import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N27_1CapTV
import IGBlueprint.Lib.N27_1Range
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_1Tested
import IGBlueprint.Lib.N27_1Lands

/-! Node 27.1 (board draft, igc-c2): assembly. Part A (small symmetric WallTrial) and Part B
(ShrinkingTrials) are combined into the frozen statement. The final `n27_1_of` takes the five
exact premises once Parts A and B are proved from them. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem n27_1_of_parts {k : ℝ}
    (hA : ∀ (e : Side) (δ : ℝ), 0 < δ → δ ≤ 2 → WallTrial k e (Ioo (-δ) δ))
    (hB : ShrinkingTrials k) : Goal k :=
  ⟨wallTrial_of_small hA, hB⟩

/-- The current reduction: 27.1 follows from small symmetric wall trials (Part A, whose remaining
inputs are I-c…I-f for `wallTrial_of_fieldRoute`) and the Part B interface `EventLower`
(S-c, H0 and the per-cap estimate (L1′_H0)). Intermediate only, not a root premise. -/
theorem n27_1_of_eventLower {k : ℝ}
    (hA : ∀ (e : Side) (δ : ℝ), 0 < δ → δ ≤ 2 → WallTrial k e (Ioo (-δ) δ))
    (hB : EventLower k) : Goal k :=
  n27_1_of_parts hA (shrinkingTrials_of_eventLower hB)

/-- **I-e reduction.** Membership in `wallSet` from the decoded clauses: e1 in prefix form
(`N27_1Range`), e2 (fresh), e3 (lands), and e4 in terminal-index form (`N27_1WallGap`). -/
theorem mem_wallSet_of {k : ℝ} (hk : flowing k) {e : Side} {J : Set ℝ}
    {y : MaxPair (around hWin Complex.I)}
    (h1 : ∀ i, (Ray.geometry hWin Complex.I y.1 i).finiteTrace ⊆ Metric.ball (0 : ℂ) 2)
    (h2 : ∃ s, Ray.fresh hWin Complex.I y.1 s) {x : ℝ} (hx : x ∈ J) (hx2 : |x| < 2)
    (h3 : Ray.lands hWin Complex.I y.1 (realPt x))
    (h4 : (Passage.ray hWin Complex.I y.1 k 0).terminalIndex x (e.select (0 : ℤ) 1)) :
    y ∈ wallSet k e J :=
  ⟨rangeAt_subset_ball h1, h2, x, hx, hx2, h3,
    (ray_wallGap_iff hk hWin Complex.I y.1 x e).2 h4⟩

/-- **(e3) under the wall law.** Almost surely, freshness at `s` and shrinking decoded trace
differences around `w` give landing at `w` (consistency and prefix regularity are almost sure). -/
theorem ae_lands_of_decoded (h22 : H22) {k : ℝ} (hk : flowing k) (m : ℝ) :
    ∀ᵐ y ∂maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m), ∀ (s : ℝ) (w : Sph),
      Ray.fresh hWin Complex.I y.1 s →
      (∀ ε > 0, ∃ i, s < Ray.endTime (around hWin Complex.I) y.1 i ∧ ∀ j,
        (Ray.geometry hWin Complex.I y.1 j).finiteTrace \
          (Ray.geometry hWin Complex.I y.1 i).finiteTrace ⊆ {q | sdist (pt q) w < ε}) →
      Ray.lands hWin Complex.I y.1 w := by
  have hp := flow_good' hk
  have hU := properData_aroundI m
  have hex := exhausts_exhauster h22 hp hU
  obtain ⟨-, hcons, hlaw⟩ := maximal_spec h22 hp hU
  have hreg := ae_prefixRegular_of_exitLaws hlaw fun i => exitJoint_spec h22 hp hU (hex.1 i).1
  filter_upwards [hcons, hreg] with y hc hr s w hf htr
  exact lands_of_regular hex hc hr hf htr

end IGBlueprint.Lib.N27_1
