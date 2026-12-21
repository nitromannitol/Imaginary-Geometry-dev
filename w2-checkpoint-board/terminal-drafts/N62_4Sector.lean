import IGBlueprint.S60Shore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.N27_2Bank

/-! Compactness of the terminal chart and containment of actual terminal
subarcs in its relative neighborhood. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N62_4

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The frozen closed half disk is compact in the sphere. -/
theorem compact_base (r : ℝ) : IsCompact ((pt '' closure (halfDisk r))) := by
  exact ((isBounded_ball.subset (show halfDisk r⊆ball (0:ℂ) r from inter_subset_right)).isCompact_closure).image
    OnePoint.continuous_coe

theorem inv_spec {F : SphereMap} {r : ℝ} {z : Sph} (hz : z∈F '' (pt '' closure (halfDisk r))) :
    InverseOn F (pt '' closure (halfDisk r)) z ∈ (pt '' closure (halfDisk r)) ∧ F (InverseOn F (pt '' closure (halfDisk r)) z)=z := by
  exact Classical.epsilon_spec hz

theorem inv_left {F : SphereMap} {r : ℝ} (hFi : InjOn F (pt '' closure (halfDisk r)))
    {z : Sph} (hz : z∈(pt '' closure (halfDisk r))) : InverseOn F (pt '' closure (halfDisk r)) (F z)=z := by
  have h := inv_spec (show F z∈F '' (pt '' closure (halfDisk r)) from ⟨z,hz,rfl⟩)
  exact hFi h.1 hz h.2

/-- The chosen inverse is continuous on the actual terminal sector. -/
theorem continuousOn_inv {F : SphereMap} {r : ℝ} (hFc : ContinuousOn F (pt '' closure (halfDisk r)))
    (hFi : InjOn F (pt '' closure (halfDisk r))) :
    ContinuousOn (InverseOn F (pt '' closure (halfDisk r))) (F '' (pt '' closure (halfDisk r))) := by
  have h := LiftedFuture.continuousOn_invFunOn (compact_base r) hFc hFi
  refine h.congr ?_
  rintro _ ⟨z,hz,rfl⟩
  exact (inv_left hFi hz).trans (hFi.leftInvOn_invFunOn hz).symm

/-- A curve approaching the terminal access has a nondegenerate suffix
in every relative terminal neighborhood, including the endpoint. -/
theorem suffix_in {c : Curve} {E : Set Sph} {y : Sph}
    (htrace : c.trace⊆closure half) (hend : c.finish=y)
    (hE : E∈𝓝[closure half] y) :
    ∃ u∈Ioo (0:ℝ) 1, (c.part u 1).trace⊆E := by
  obtain ⟨V,hV,hVE⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hE
  have hlim : Tendsto c.run (𝓝 1) (𝓝 y) := by
    rw [←hend]
    exact (N17_2Window.continuous_run c).continuousAt
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.1 (hlim hV)
  let u : ℝ := 1-min (δ/2) (1/2)
  have hmin : 0 < min (δ/2) (1/2) := lt_min (by linarith) (by norm_num)
  have hu : u∈Ioo (0:ℝ) 1 := ⟨by dsimp [u]; linarith [min_le_right (δ/2) (1/2)],by dsimp [u]; linarith⟩
  refine ⟨u,hu,?_⟩
  rw [N15_1.trace_part c hu.1.le hu.2.le le_rfl]
  rintro _ ⟨t,ht,rfl⟩
  apply hVE
  refine ⟨hδV ?_,htrace ⟨t,⟨hu.1.le.trans ht.1,ht.2⟩,rfl⟩⟩
  rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.2 ht.2)]
  have hm := min_le_left (δ/2) (1/2)
  dsimp [u] at ht
  linarith [ht.1]

/-- Both physical tail pieces can be taken in their actual closed
sector. This result is independent of the earlier path histories. -/
theorem sector_suffix {F : SphereMap} {r : ℝ} {c : Curve}
    (hF : F '' (pt '' closure (halfDisk r))∈𝓝[closure half] pole)
    (htrace : c.trace⊆closure half) (hend : c.finish=pole) :
    ∃ u∈Ioo (0:ℝ) 1, (c.part u 1).trace⊆F '' (pt '' closure (halfDisk r)) ∧ (c.part u 1).subarc c := by
  obtain ⟨u,hu,hsub⟩ := suffix_in htrace hend hF
  refine ⟨u,hu,hsub,?_⟩
  exact ⟨u,⟨hu.1.le,hu.2.le⟩,1,⟨hu.2.le,le_rfl⟩,rfl⟩

end IGBlueprint.Lib.N62_4

#print axioms IGBlueprint.Lib.N62_4.compact_base
#print axioms IGBlueprint.Lib.N62_4.continuousOn_inv
#print axioms IGBlueprint.Lib.N62_4.suffix_in
#print axioms IGBlueprint.Lib.N62_4.sector_suffix
