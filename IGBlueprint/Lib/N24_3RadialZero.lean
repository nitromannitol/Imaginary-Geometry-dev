import IGBlueprint.Lib.N24_3RadialAssembly

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The frozen disk generation relation at time zero is valid for
every continuous driver, with the identity closed inverse and the
literal driving circle access. -/
theorem diskGenerated_at_zero {W : Angle} (hW : Continuous W) :
    diskGenerated W 0 := by
  have hsol : ∀ z∈D,∃ Y,DiskSol W 0 z Y ∧ Y (0:ℝ≥0)=id z := by
    intro z hz
    refine ⟨fun _=>z,⟨rfl,fun _ _=>hz,fun u hu=>?_⟩,rfl⟩
    simp only [NNReal.coe_zero,Icc_self] at hu ⊢
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    exact HasFDerivWithinAt.singleton
  obtain ⟨hD,hMap,hInv⟩ := radial_inverse_identity hW hsol (bijOn_id D) (mapsTo_id D)
    (fun _ _=>rfl) continuousOn_id
  have hder : deriv (radialMap W 0) 0=(Real.exp (0:ℝ≥0):ℂ) := by
    rw [hMap.deriv isOpen_ball (mem_ball_self one_pos),deriv_id]
    simp
  have htip : radialTip W 0=cis (W 0) := hInv (show cis (W 0)∈closure D by
    rw [show D=ball (0:ℂ) 1 from rfl,closure_ball (0:ℂ) one_ne_zero,mem_closedBall_zero_iff,norm_cis])
  have htrace : D\radialTip W '' Icc 0 (0:ℝ≥0)=D := by
    rw [Icc_self,image_singleton,htip]
    refine Disjoint.sdiff_eq_left ?_
    exact Set.disjoint_left.2 fun z hz hz' => by
      rw [mem_singleton_iff.1 hz'] at hz
      change cis (W 0)∈ball (0:ℂ) 1 at hz
      rw [mem_ball_zero_iff,norm_cis] at hz
      exact lt_irrefl _ hz
  have hcomp : connectedComponentIn D (0:ℂ)=D := by
    exact Subset.antisymm (connectedComponentIn_subset _ _)
      ((convex_ball (0:ℂ) 1).isPreconnected.subset_connectedComponentIn (mem_ball_self one_pos) Subset.rfl)
  exact ⟨continuousOn_id.congr (fun z hz=>hInv hz),
    differentiable_id.differentiableOn.congr (fun z hz=>hInv (subset_closure hz)),
    by rw [hD];exact (bijOn_id _).congr (hInv.mono subset_closure).symm,
    by
      rw [hD]
      exact ⟨fun z hz=>by rw [hInv (subset_closure hz),id_eq,hMap hz] <;> rfl,
        fun z hz=>by rw [hMap hz,id_eq,hInv (subset_closure hz)] <;> rfl⟩,
    hder,by rw [hD,htrace,hcomp]⟩

end IGBlueprint.Lib.N24_3
