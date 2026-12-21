import IGBlueprint.S62Terminal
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
theorem compact_base (r : ℝ) : IsCompact (EndChart.base r) := by
  unfold EndChart.base
  exact ((isBounded_ball.subset (show halfDisk r⊆ball (0:ℂ) r from inter_subset_right)).isCompact_closure).image
    OnePoint.continuous_coe

theorem inv_spec {F : EndChart} {r : ℝ} {z : Sph} (hz : z∈F.f '' EndChart.base r) :
    F.inv r z ∈ EndChart.base r ∧ F.f (F.inv r z)=z := by
  exact Classical.epsilon_spec hz

theorem inv_left {F : EndChart} {r : ℝ} {s : Side} {y : Sph} (hF : F.sector r s y)
    {z : Sph} (hz : z∈EndChart.base r) : F.inv r (F.f z)=z := by
  have h := inv_spec (show F.f z∈F.f '' EndChart.base r from ⟨z,hz,rfl⟩)
  exact hF.2.2.2.1 h.1 hz h.2

/-- The chosen inverse is continuous on the actual terminal sector. -/
theorem continuousOn_inv {F : EndChart} {r : ℝ} {s : Side} {y : Sph} (hF : F.sector r s y) :
    ContinuousOn (F.inv r) (F.f '' EndChart.base r) := by
  have h := LiftedFuture.continuousOn_invFunOn (compact_base r) hF.2.2.1 hF.2.2.2.1
  refine h.congr ?_
  rintro _ ⟨z,hz,rfl⟩
  exact (inv_left hF hz).trans (hF.2.2.2.1.leftInvOn_invFunOn hz).symm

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
theorem sector_suffix {F : EndChart} {r : ℝ} {s : Side} {D : HeldStage}
    (hF : F.sector r s pole) (htrace : D.X.path.trace⊆closure half) (hend : D.X.path.finish=pole) :
    ∃ u∈Ioo (0:ℝ) 1, F.carries D r (D.X.path.part u 1) := by
  obtain ⟨u,hu,hsub⟩ := suffix_in htrace hend hF.2.2.2.2.1
  refine ⟨u,hu,hsub,?_⟩
  exact ⟨u,⟨hu.1.le,hu.2.le⟩,1,⟨hu.2.le,le_rfl⟩,rfl⟩

end IGBlueprint.Lib.N62_4

#print axioms IGBlueprint.Lib.N62_4.compact_base
#print axioms IGBlueprint.Lib.N62_4.continuousOn_inv
#print axioms IGBlueprint.Lib.N62_4.suffix_in
#print axioms IGBlueprint.Lib.N62_4.sector_suffix
