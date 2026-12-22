import IGBlueprint.Lib.N30_1DiskEmbedding
import IGBlueprint.Lib.N25_6JordanEnds
import IGBlueprint.Lib.N5_4ChartCollar
import IGBlueprint.Lib.N27_3_RealWindow

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open InteractingSLE.WangWu (jordanIn)
open N30_1Arc

theorem FaceHomeo (h : ℂ ≃ₜ ℂ) :
    JordanMap.IsJordanCurve (h '' Γ₀) ∧
    jordanIn (h '' Γ₀) = h '' (IGBlueprint.H ∩ IGBlueprint.D) := by
  obtain ⟨G, hG, hGb⟩ := exists_homeo_param (continuousOn_loop isArc_u₀ isArc_v₀)
    (injOn_loop isArc_u₀ isArc_v₀ disjoint_u₀_v₀)
  rw [Γ₀_eq, jordanIn_model] at hGb
  have hGs : G '' sphere (0 : ℂ) 1 = Γ₀ := by
    rw [← Γ₀_eq]
    exact image_congr hG
  let v := G.trans h
  have hvs : v '' sphere (0 : ℂ) 1 = h '' Γ₀ := by
    rw [← hGs, image_image]
    rfl
  have hvb : v '' ball (0 : ℂ) 1 = h '' (IGBlueprint.H ∩ IGBlueprint.D) := by
    refine Eq.trans ?_ (congrArg (fun S => h '' S) hGb)
    rw [image_image]
    rfl
  refine ⟨⟨v, v.continuous.continuousOn, v.injective.injOn, hvs⟩, ?_⟩
  rw [← hvs, ← hvb]
  exact (N30_1DiskEmbedding.image_disk_eq_jordanIn v.continuous.continuousOn v.injective.injOn
    (v.isOpenMap _ isOpen_ball)).symm

end IGBlueprint.Lib.N27_1
