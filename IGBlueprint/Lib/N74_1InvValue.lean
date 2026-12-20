import IGBlueprint.Lib.SphereTopology

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N74_1Kernel
open IGBlueprint

theorem continuousAt_invValue {y : Sph} (hy : y ≠ pt 0) :
    ContinuousAt (fun y : Sph => (value y)⁻¹) y := by
  induction y using OnePoint.rec with
  | infty =>
    show Tendsto _ (𝓝 (OnePoint.infty : Sph)) _
    rw [OnePoint.nhds_infty_eq]
    refine Tendsto.sup ?_ ?_
    · rw [tendsto_map'_iff, Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      have h1 : (fun y : Sph => (value y)⁻¹) ∘ ((↑) : ℂ → Sph) = fun w => w⁻¹ := rfl
      have h2 : (value (OnePoint.infty : Sph))⁻¹ = 0 := inv_zero
      rw [h1]
      show Tendsto (fun w : ℂ => w⁻¹) _ (𝓝 (value (OnePoint.infty : Sph))⁻¹)
      rw [h2]
      exact tendsto_inv₀_cobounded
    · exact tendsto_pure_nhds _ _
  | coe w =>
    have hw : w ≠ 0 := fun h => hy (by rw [h]; rfl)
    have hv : ContinuousAt value ((w : OnePoint ℂ)) := by
      rw [OnePoint.continuousAt_coe]
      exact continuousAt_id
    exact hv.inv₀ hw

end IGBlueprint.Lib.N74_1Kernel
