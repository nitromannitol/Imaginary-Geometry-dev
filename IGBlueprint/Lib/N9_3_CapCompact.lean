import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_StripInterior

/-! 9.3/14. The cap is compact. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem CapCompact {f : SphereMap} {U : Region} (hf : Extended f half U)
    (hu : U ⊆ half) {s : Side} {x : ℂ} {v r : ℝ} (hv : 0 < v) (hvr : v < r/4)
    (hx : pt x ∉ U) (ho : Disjoint (pt '' Metric.ball x r) (f '' closure s.opp.physicalRay)) :
    IsCompact (Sclosed ∩ (fun z : ℂ => f (logPoint z)) ⁻¹' (pt '' Metric.closedBall x v)) ∧
    ∃ B : ℝ, ∀ z ∈ Sclosed, B < |z.re| →
      f (logPoint z) ∉ pt '' Metric.closedBall x (r/2) := by
  have hr : 0 < r := by linarith
  have hD : ∀ t : ℝ, IsClosed (pt '' Metric.closedBall x t) := fun t =>
    ((isCompact_closedBall x t).image OnePoint.continuous_coe).isClosed
  set T := closure half ∩ f ⁻¹' (pt '' Metric.closedBall x (r/2)) with hT
  have hTc : IsCompact T :=
    (hf.2.preimage_isClosed_of_isClosed isClosed_closure (hD _)).isCompact
  have hsub : pt '' Metric.closedBall x (r/2) ⊆ pt '' Metric.ball x r :=
    image_mono (Metric.closedBall_subset_ball (by linarith))
  have havoid : ∀ p ∈ closure s.opp.physicalRay, p ∉ T := fun p hp h =>
    Set.disjoint_left.1 ho (hsub h.2) ⟨p, hp, rfl⟩
  have hrange : T ⊆ range pt := by
    intro p hp
    have hne : p ≠ pole := fun h => havoid pole (pole_mem_closure_ray _) (h ▸ hp)
    exact ⟨value p, N17_2Chart.pt_value hne⟩
  set K := pt ⁻¹' T with hK
  have hKc : IsCompact K := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff]
    have e : ((↑) : ℂ → OnePoint ℂ) '' K = T := image_preimage_eq_of_subset hrange
    rw [e]; exact hTc
  have hK0 : ∀ w ∈ K, ‖w‖ ∈ ({0}ᶜ : Set ℝ) := by
    intro w hw h
    have : w = 0 := norm_eq_zero.1 h
    exact havoid (pt 0) (pt_zero_mem_closure_ray _) (this ▸ hw)
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (f := fun w : ℂ => Real.log ‖w‖)
    (Real.continuousOn_log.comp continuous_norm.continuousOn hK0)
  have hfar : ∀ z ∈ Sclosed, B < |z.re| →
      f (logPoint z) ∉ pt '' Metric.closedBall x (r/2) := by
    intro z hz hzB h
    have hw : Complex.exp z ∈ K := ⟨logPoint_mem_closure_half hz, h⟩
    have := hB _ hw
    rw [Complex.norm_exp, Real.log_exp, Real.norm_eq_abs] at this
    exact absurd hzB (not_lt.2 this)
  refine ⟨?_, B, hfar⟩
  have hSc : IsClosed Sclosed :=
    (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded
    ((StripInterior hf hu).1.preimage_isClosed_of_isClosed hSc (hD v)) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := B + π)).subset fun z hz => ?_
  have h1 : |z.re| ≤ B := not_lt.1 fun h =>
    hfar z hz.1 h (image_mono (Metric.closedBall_subset_closedBall (by linarith)) hz.2)
  have h2 : |z.im| ≤ π := by rw [abs_of_nonneg hz.1.1]; exact hz.1.2
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add h1 h2)

end IGBlueprint.Lib.N9_3
