import IGBlueprint.Lib.N30_1DiskEmbedding
import IGBlueprint.Lib.N25_6JordanEnds
import IGBlueprint.Lib.N5_4ChartCollar
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1_FaceHomeo

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open InteractingSLE.WangWu (jordanIn)
open N30_1Arc

theorem FlatFace (f : Flattening) (e : Side) :
    ∃ (Γ U : Set ℂ), JordanMap.IsJordanCurve Γ ∧ jordanIn Γ = U ∧
      f.F.symm 0 ∈ Γ ∧ (∃ b ∈ Γ, f.F.symm 0 ≠ b) ∧
      ∀ z, z ∈ U ↔ e.sign * (f.F z).im < 0 ∧ ‖f.F z‖ < 1 := by
  obtain ⟨j, hj, hn, h0⟩ : ∃ j : ℂ ≃ₜ ℂ, (∀ w, (j.symm w).im = -(e.sign * w.im)) ∧
      (∀ w, ‖j.symm w‖ = ‖w‖) ∧ j 0 = 0 := by
    cases e
    · exact ⟨Homeomorph.refl ℂ, fun w => by simp [Side.sign], fun w => by simp, by simp⟩
    · exact ⟨Homeomorph.neg ℂ, fun w => by simp [Side.sign], fun w => by simp, by simp⟩
  let h := j.trans f.F.symm
  have hb := FaceHomeo h
  have hz0 : h 0 = f.F.symm 0 := by
    show f.F.symm (j 0) = f.F.symm 0
    rw [h0]
  have m0 : (0 : ℂ) ∈ Γ₀ := Or.inl ⟨1 / 2, by norm_num, by simp [u₀]⟩
  have m1 : (1 : ℂ) ∈ Γ₀ := Or.inl ⟨1, by norm_num, by norm_num [u₀]⟩
  refine ⟨h '' Γ₀, h '' (IGBlueprint.H ∩ IGBlueprint.D), hb.1, hb.2, ⟨0, m0, hz0⟩,
    ⟨h 1, mem_image_of_mem _ m1, ?_⟩, fun z => ?_⟩
  · rw [← hz0]
    exact h.injective.ne zero_ne_one
  · have hz : z ∈ h '' (IGBlueprint.H ∩ IGBlueprint.D) ↔
        j.symm (f.F z) ∈ IGBlueprint.H ∩ IGBlueprint.D := by
      rw [h.image_eq_preimage_symm]
      rfl
    rw [hz]
    show 0 < (j.symm (f.F z)).im ∧ j.symm (f.F z) ∈ ball (0 : ℂ) 1 ↔ _
    rw [mem_ball_zero_iff, hj, hn, neg_pos]

end IGBlueprint.Lib.N27_1
