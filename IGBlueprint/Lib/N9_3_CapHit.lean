import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N9_3_StripInterior

/-! 9.3/18. A visit to the physical ball enters the cap. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem CapHit {f : SphereMap} {U : Region} (hf : Extended f half U)
    (hu : U ⊆ half) {s : Side} {x : ℂ} {v r : ℝ} (hv : 0 < v) (hvr : v < r/4)
    (hx : pt x ∉ U) (ho : Disjoint (pt '' Metric.ball x r) (f '' closure s.opp.physicalRay)) :
    ∀ c : Curve, c.trace ⊆ closure half →
    ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty →
    enters c (Sclosed ∩ (fun z : ℂ => f (logPoint z)) ⁻¹' (pt '' Metric.closedBall x v)) := by
  intro c hc ⟨p, hp, hpv⟩
  have htr : (c.map f).trace = f '' c.trace := by
    rw [N17_2Chart.map_eq isClosed_closure.isCompact hc hf.2, N15_3G1Cut.trace_ofRaw]
    ext q
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨c.rep u, N17_2Chart.rep_mem_trace c u, rfl⟩
    · rintro ⟨_, hb, rfl⟩
      rw [N15_3G1Cut.trace_eq_range] at hb
      obtain ⟨u, rfl⟩ := hb
      exact ⟨u, rfl⟩
  have hp' : pt p ∈ (c.map f).trace := hp
  rw [htr] at hp'
  obtain ⟨b, hb, hfb⟩ := hp'
  have hball : pt p ∈ pt '' Metric.ball x r := by
    refine ⟨p, ?_, rfl⟩
    rw [Metric.mem_ball] at hpv ⊢
    linarith
  have hnot : b ∉ closure s.opp.physicalRay := fun h =>
    Set.disjoint_left.1 ho hball ⟨b, h, hfb⟩
  have hbp : b ≠ pole := fun h => hnot (h ▸ pole_mem_closure_ray s.opp)
  have hb0 : b ≠ pt 0 := fun h => hnot (h ▸ pt_zero_mem_closure_ray s.opp)
  set z := value b with hz
  have hbz : pt z = b := N17_2Chart.pt_value hbp
  have hz0 : z ≠ 0 := fun h => hb0 (by rw [← hbz, h])
  have him : 0 ≤ z.im := by
    have h1 : b ∈ closure half := hc hb
    rw [← hbz] at h1
    exact N1_1.mem_closure_half h1
  have he : logPoint (Complex.log z) = b := by
    show pt (Complex.exp (Complex.log z)) = b
    rw [Complex.exp_log hz0, hbz]
  have hS : Complex.log z ∈ Sclosed := by
    refine ⟨?_, ?_⟩
    · rw [Complex.log_im]; exact Complex.arg_nonneg_iff.2 him
    · rw [Complex.log_im]; exact Complex.arg_le_pi _
  refine ⟨Complex.log z, ⟨hS, he ▸ hb⟩, hS, p, ?_, ?_⟩
  · exact Metric.ball_subset_closedBall hpv
  · show pt p = f (logPoint (Complex.log z))
    rw [he, hfb]

end IGBlueprint.Lib.N9_3
