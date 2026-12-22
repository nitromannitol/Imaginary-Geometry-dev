import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_RadialTest
import IGBlueprint.Lib.N9_3_ConformalEnergy
import IGBlueprint.Lib.N9_3_StripInterior
import IGBlueprint.Lib.N9_3_CapCompact
import IGBlueprint.Lib.N9_3_CapBank

/-! 9.3/16. The strip test attached to a physical ball. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem MakeTest {f : SphereMap} {U : Region} (hf : Extended f half U)
    (hu : U ⊆ half) {s : Side} {x : ℂ} {v r : ℝ} (hv : 0 < v) (hvr : v < r/4)
    (hx : pt x ∉ U) (ho : Disjoint (pt '' Metric.ball x r) (f '' closure s.opp.physicalRay)) :
    ∃ R : StripTest, R.valid ∧
    R.area = (Sclosed ∩ (fun z : ℂ => f (logPoint z)) ⁻¹' (pt '' Metric.closedBall x v)) ∧
    R.atBank = s ∧ R.cost = 256 * π / Real.log (r/(2*v)) := by
  obtain ⟨ψ, hψc, hψd, hψs, h1, h0, hE⟩ := RadialTest (x := x) hv hvr
  obtain ⟨hcont, hval, hdiff, hbij, hinj⟩ := StripInterior hf hu
  obtain ⟨hcpt, B, hB⟩ := CapCompact hf hu hv hvr hx ho
  have hr : 0 < r := by linarith
  have hlog : 0 < Real.log (r/(2*v)) := by
    refine Real.log_pos ?_
    rw [one_lt_div (by positivity)]; linarith
  set q : ℂ → ℝ := fun z => ψ (f (logPoint z)) with hq
  have henergy : CutoffEnergy SWin q (256 * π / Real.log (r/(2*v))) := by
    obtain ⟨g, h, w1, w2, hle⟩ := ConformalEnergy (G := localCoord f ∘ Complex.exp) hdiff hinj
      hψd hψs (u := q) (fun z hz => by
        show ψ (f (logPoint z)) = ψ (pt (localCoord f (Complex.exp z)))
        rw [hval z hz])
    refine ⟨g, h, w1, w2, hle.trans ?_⟩
    have := mul_le_mul_of_nonneg_left hE (zero_le_two (α := ℝ))
    refine this.trans_eq ?_
    ring
  refine ⟨⟨Sclosed ∩ (fun z : ℂ => f (logPoint z)) ⁻¹' (pt '' Metric.closedBall x v), univ, q,
    256 * π / Real.log (r/(2*v)), s⟩,
    ⟨isOpen_univ, inter_subset_left, hcpt.isClosed, hψc.comp_continuousOn hcont,
      fun z hz => h1 _ hz.2, fun z _ hzi => ?_, fun z _ h => absurd (mem_univ z) h,
      ⟨B, fun z hz hzB => ?_⟩, CapBank hf hu hv hvr hx ho,
      div_nonneg (by positivity) hlog.le, henergy⟩, rfl, rfl, rfl⟩
  · refine h0 _ fun h => ?_
    exact Set.disjoint_left.1 ho (image_mono (Metric.ball_subset_ball (by linarith)) h)
      ⟨_, subset_closure (logPoint_mem_ray hzi), rfl⟩
  · exact h0 _ fun h => hB z hz hzB (image_mono Metric.ball_subset_closedBall h)

end IGBlueprint.Lib.N9_3
