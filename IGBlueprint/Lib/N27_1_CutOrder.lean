import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1_CutHelpers

/-! Node 27.1, piece 8.02: the fields and remaining windows at the early and final cuts are ordered. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open N22_1 InteractingSLE.GFF
open N25_2

namespace Items

section
variable {U : Window} {k : ℝ} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
    {τ : PlaneRay → ℝ} {M : ExitPair U → Fld U}

theorem cutOrder (hM : CutMean k m J τ M) (q : ℚ) :
    let t := fun b => min (q:ℝ) (τ b)
    cutG J t ≤ cutG J τ ∧ cutG J τ ≤ (inferInstance : MeasurableSpace (ExitPair U)) ∧
    ∀ x : ExitPair U, remWin τ x ≤ remWin t x ∧ remWin t x ≤ U := by
  intro t
  refine ⟨?_, cutG_le J τ, fun x => ⟨?_, ?_⟩⟩
  · set Φ : ℝ × PlaneRay → ℝ × PlaneRay := fun y =>
      (min (q:ℝ) y.1, (N20_0.planeContinuous y.2).absolute (min (q:ℝ) y.1)) with hΦ
    have hm : Measurable fun y : ℝ × PlaneRay => min (q:ℝ) y.1 :=
      measurable_const.min measurable_fst
    have hΦm : Measurable Φ := hm.prodMk (N22_1.measurable_absolute_cont
      (N20_0.measurable_planeContinuous.comp measurable_snd)
      (fun y => N20_0.planeContinuous_cont y.2) hm)
    refine readSigma_mono_of_ae_comp hΦm ?_
    filter_upwards [hM.2.2.2.2.1] with x hx
    have hc := absolute_cont_of_admissible hx.1
    have he : N20_0.planeContinuous (x.1.absolute (τ x.1)) = x.1.absolute (τ x.1) := by
      simp [N20_0.planeContinuous, hc]
    have h2 : (x.1.absolute (τ x.1)).absolute (min (q:ℝ) (τ x.1))
        = x.1.absolute (min (q:ℝ) (τ x.1)) := by
      unfold PlaneRay.absolute
      congr 1 <;> funext s <;> simp only [Function.comp_apply] <;>
        rw [← min_assoc (τ x.1), min_eq_right (min_le_right (q:ℝ) (τ x.1))]
    simp only [oldObs, hΦ, he, h2, t]
  · exact interior_mono (sdiff_subset_sdiff_right
      (insert_subset_insert (image_mono (Iic_subset_Iic.2 (min_le_right _ _)))))
  · exact interior_subset.trans sdiff_subset
end

end Items
end IGBlueprint.Lib.N27_1.Q025
