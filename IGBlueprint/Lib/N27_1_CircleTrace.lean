import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N27_1_CircleStop

/-! Node 27.1, card 61: the stopped trace in the half plane. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem CircleTrace {O : Window} {a : PlaneRay} (hs : a.stoppedAt O)
    (ha : a.admissibleTo (a.exitTime O)) (ho : ball (0 : ℂ) (1/2) ⊆ points O) :
    IsCompact (tipSet a) ∧ IsConnected (tipSet a) ∧ Complex.I ∈ tipSet a ∧
    tipSet a ⊆ closedBall Complex.I (1/2) ∧ tipPoint a ∈ tipSet a ∧
    dist (tipPoint a) Complex.I = 1/2 := by
  obtain ⟨-, hdist, hin⟩ := CircleStop hs ha ho
  have hc : Continuous a.η := (N22_1.continuous_stopped_plane hs ha).1.2
  have h0 : Tendsto a.η atBot (𝓝 0) := ha.1.1
  have hT : ‖a.η (a.exitTime tipBall)‖ = 1/2 := by
    have h := hdist
    rwa [tipPoint, dist_eq_norm, add_sub_cancel_right] at h
  have hsh : Continuous (fun z : ℂ => z + Complex.I) := continuous_id.add continuous_const
  refine ⟨(N25_1.isCompact_trace_of_cont hc h0 _).image hsh,
    (N25_1.isConnected_trace_of_cont hc h0 _).image _ hsh.continuousOn,
    ⟨0, mem_insert _ _, zero_add _⟩, ?_,
    ⟨_, mem_insert_of_mem _ ⟨_, self_mem_Iic, rfl⟩, rfl⟩, hdist⟩
  rintro _ ⟨w, hw, rfl⟩
  show dist (w + Complex.I) Complex.I ≤ 1/2
  rw [dist_eq_norm, add_sub_cancel_right]
  rcases hw with rfl | ⟨t, ht, rfl⟩
  · simp
  · rcases (mem_Iic.1 ht).lt_or_eq with h | h
    · exact (hin t h).le
    · rw [h, hT]

end IGBlueprint.Lib.N27_1
