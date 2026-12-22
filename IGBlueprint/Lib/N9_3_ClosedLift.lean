import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N17_2Chart

set_option autoImplicit false

/-! 9.3/54. A closed argument lift on the half-plane. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

theorem ClosedLift {F : Sph → ℂ} (hc : ContinuousOn F (closure half))
    (hn : ∀ z ∈ closure half, F z ≠ 0) :
    ∃ A : Sph → ℝ, ContinuousOn A (closure half) ∧
      ∀ z ∈ closure half, ArgOf (A z) (F z) := by
  set T := HydroBdry.T
  have hD : closure disc = pt '' Metric.closedBall (0:ℂ) 1 := by
    have e : closure (Metric.ball (0:ℂ) 1) = Metric.closedBall 0 1 :=
      closure_ball 0 one_ne_zero
    refine subset_antisymm ?_ ?_
    · refine closure_minimal (image_mono Metric.ball_subset_closedBall) ?_
      exact ((isCompact_closedBall (0:ℂ) 1).image OnePoint.continuous_coe).isClosed
    · rw [← e]
      exact image_closure_subset_closure_image OnePoint.continuous_coe
  have hT : T '' closure half = pt '' Metric.closedBall (0:ℂ) 1 := by
    rw [T.image_closure, HydroBdry.T_image_half, hD]
  have hsymm : MapsTo (fun w : ℂ => T.symm (pt w)) (Metric.closedBall 0 1) (closure half) := by
    intro w hw
    have h : pt w ∈ T '' closure half := hT ▸ mem_image_of_mem _ hw
    obtain ⟨z, hz, hzw⟩ := h
    show T.symm (pt w) ∈ closure half
    rw [← hzw, T.symm_apply_apply]
    exact hz
  set G : ℂ → ℂ := fun w => F (T.symm (pt w)) with hG
  have hGc : ContinuousOn G (Metric.closedBall 0 1) :=
    hc.comp (T.symm.continuous.comp OnePoint.continuous_coe).continuousOn hsymm
  have hGn : ∀ w ∈ Metric.closedBall (0:ℂ) 1, G w ≠ 0 := fun w hw => hn _ (hsymm hw)
  have h0 : (0:ℂ) ∈ Metric.closedBall (0:ℂ) 1 := Metric.mem_closedBall_self zero_le_one
  have ha0 : ArgOf (G 0).arg (G 0) :=
    ⟨hGn 0 h0, (Complex.norm_mul_exp_arg_mul_I (G 0)).symm⟩
  obtain ⟨a, hac, _, haa⟩ := N5_3LiftBase.exists_arg_lift_convex
    (convex_closedBall (0:ℂ) 1) hGc hGn h0 ha0
  have hval : ∀ z ∈ closure half,
      value (T z) ∈ Metric.closedBall (0:ℂ) 1 ∧ pt (value (T z)) = T z := by
    intro z hz
    have h : T z ∈ pt '' Metric.closedBall (0:ℂ) 1 := hT ▸ mem_image_of_mem _ hz
    obtain ⟨w, hw, hwz⟩ := h
    rw [← hwz]
    exact ⟨hw, rfl⟩
  refine ⟨fun z => a (value (T z)), ?_, fun z hz => ?_⟩
  · have hv : ContinuousOn (fun z => value (T z)) (closure half) := by
      intro z hz
      have h1 : ContinuousAt value (T z) := by
        rw [← (hval z hz).2]
        exact OnePoint.continuousAt_coe.2 continuousAt_id
      exact (h1.comp T.continuous.continuousAt).continuousWithinAt
    exact hac.comp hv (fun z hz => (hval z hz).1)
  · have h := haa _ (hval z hz).1
    have e : G (value (T z)) = F z := by
      show F (T.symm (pt (value (T z)))) = F z
      rw [(hval z hz).2, T.symm_apply_apply]
    rwa [e] at h

end IGBlueprint.Lib.N9_3
