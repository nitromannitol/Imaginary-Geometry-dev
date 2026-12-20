import IGBlueprint.Lib.N22_1PinnedPlaneSplit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Restoring a common mass by the collar pin also restores the
distributional mean prediction. This works for arbitrary ambient
distributions, including trace contributions. -/
theorem restore_mean_pin_limit (M : PlaneField) (α : PlaneTest) (hα : mass α=1)
    (φ : PlaneTest) (χ : ℕ→PlaneTest) (hmass : ∀ n,mass (χ n)=mass φ)
    (h : Tendsto (fun n=>M (pinZeroTest α hα (χ n)).1) atTop
      (𝓝 (M (pinZeroTest α hα φ).1))) :
    Tendsto (fun n=>M (χ n)) atTop (𝓝 (M φ)) := by
  have he (ψ : PlaneTest) : M ψ=M (pinZeroTest α hα ψ).1+mass ψ*M α := by
    change M ψ=M (ψ-mass ψ • α)+mass ψ*M α
    rw [map_sub,map_smul]
    change M ψ=M ψ-mass ψ*M α+mass ψ*M α
    ring
  have h' := h.add_const (mass φ*M α)
  rw [←he φ] at h'
  apply h'.congr
  intro n
  rw [←hmass n,←he (χ n)]

end IGBlueprint.Lib.N22_1
