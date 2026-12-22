import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N27_1_CircleStop
import IGBlueprint.Lib.N27_1_CutComponent
import IGBlueprint.Lib.N27_1_ChartEnds

/-! Node 27.1, piece 1.03: a chart with the two marked ends at a rational cut. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1
open TipCut

theorem twoEndsAtCut {c : PlaneRay} {s : ℚ} {k : ℝ} (hk : flowing k) (e : Side)
    {O : Window} (hs : c.stoppedAt O) (ha : c.admissibleTo (c.exitTime O))
    (ho : ball (0 : ℂ) (1/2) ⊆ points O) (h : rationalAccess c s) :
    ∃ q d U F y S, H253 c s q d U F k (c.exitTime tipBall) e y S := by
  obtain ⟨hTO, _, _⟩ := CircleStop hs ha ho
  have hη : Continuous c.η := (N22_1.continuous_stopped_plane hs ha).1.2
  have hU : Continuous c.U := (N22_1.continuous_stopped_plane hs ha).1.1
  have hg : c.geometricTo (c.exitTime tipBall) := by
    obtain ⟨g0, g1, g2, g3⟩ := ha.1
    refine ⟨g0, g1.mono (Iic_subset_Iic.2 hTO), g2.mono (Iic_subset_Iic.2 hTO), fun u hu => ?_⟩
    obtain ⟨x0, x1, x2, x3⟩ := g3 u (hu.trans hTO)
    exact ⟨x0, x1, x2.mono (fun t ht => le_trans ht hTO),
      fun t ht => x3 t (le_trans ht hTO)⟩
  obtain ⟨hsT, hx, _, hKc, hKk, hKl, hKH, hpK, hKp, q, d, U, hq, hqp, hqim, hseg, hre, hcomp,
    hcp, hc0, hfut, S, hS, hSb, hSU, hsub, h0S⟩ := h
  obtain ⟨F, y, hF, hy, hF0, hFy, hs1, hs2⟩ :=
    ChartEnds hcomp hKc hKk hKl hKH hpK hKp hq hqp hseg hre hcp hc0 e
  have hpS : above c s ∈ closure S := by
    have hca : Continuous (above c) := hη.add continuous_const
    have h1 : above c '' closure (Ioc (s : ℝ) (c.exitTime tipBall)) ⊆ closure S :=
      (image_closure_subset_closure_image hca).trans (closure_mono hsub)
    refine h1 (mem_image_of_mem _ ?_)
    rw [closure_Ioc hsT.ne]
    exact left_mem_Icc.2 hsT.le
  exact ⟨q, d, U, F, y, S, hKc, hKH, hcomp, hF, hk, hg, hη, hU, hsT, hx, hy, hF0, hFy, hs1, hs2,
    hqp, hqim, hre, hseg, hfut, hS, hSb, hSU, hpS, h0S⟩

end IGBlueprint.Lib.N27_1.Q025
