import IGBlueprint.Lib.N27_1Pieces

/-! Node 27.1, piece 8.01: an early rational stop is again an exit stop. -/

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
variable {U V : Window} {J : Measure (ExitPair U)} {τ : PlaneRay → ℝ}

theorem earlyStop {q : ℚ} (ht : exitStop V J τ) :
    exitStop V J (fun b => min (q:ℝ) (τ b)) := by
  refine ⟨⟨aemeasurable_const.min ht.1.1, fun t => ?_⟩, ?_⟩
  · by_cases h : (q:ℝ) ≤ t
    · have : {ω : PlaneRay | min (q:ℝ) (τ ω) ≤ t} = univ := by
        ext ω; simp [h]
      rw [this]
      exact ⟨univ, @MeasurableSet.univ _ _, ae_of_all _ fun _ => Iff.rfl⟩
    · have : {ω : PlaneRay | min (q:ℝ) (τ ω) ≤ t} = {ω | τ ω ≤ t} := by
        ext ω; simp [min_le_iff, h]
      rw [this]
      exact ht.1.2 t
  · exact ht.2.mono fun x hx => (min_le_right _ _).trans hx
end

end Items
end IGBlueprint.Lib.N27_1.Q025
