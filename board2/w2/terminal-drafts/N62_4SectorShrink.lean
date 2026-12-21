import IGBlueprint.Lib.N62_4ExteriorCollar
import IGBlueprint.Lib.N6_3Nest

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N62_4
open N6_3Nest

/-- The relative neighborhood at a terminal pole persists on a smaller
closed reference half-disk. This follows from compactness and injectivity
of the original spherical chart. -/
theorem shrink_sector_nhd {F : SphereMap} {r ε : ℝ} (hr : 0<r) (hε : 0<ε) (hεr : ε<r)
    (hF0 : F (pt 0)=pole)
    (hFc : ContinuousOn F (pt '' closure (halfDisk r)))
    (hFi : InjOn F (pt '' closure (halfDisk r)))
    (hN : F '' (pt '' closure (halfDisk r))∈𝓝[closure half] pole) :
    F '' (pt '' closure (halfDisk ε))∈𝓝[closure half] pole := by
  let A : Set ℂ := cdisk r ∩ {z | ε≤‖z‖}
  have hAc : IsCompact A := by
    have hC : IsCompact (cdisk r) := (isCompact_closedBall (0:ℂ) r).of_isClosed_subset
      ((isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz=>mem_closedBall_zero_iff.mpr hz.2)
    exact hC.inter_right (isClosed_le continuous_const continuous_norm)
  have hP : IsCompact (pt '' A) := hAc.image OnePoint.continuous_coe
  have hPsub : pt '' A⊆pt '' closure (halfDisk r) := image_mono fun z hz=>cdisk_sub_closure hr hz.1
  have hK : IsCompact (F '' (pt '' A)) := hP.image_of_continuousOn (hFc.mono hPsub)
  have hnot : pole∉F '' (pt '' A) := by
    rintro ⟨q,⟨z,hz,rfl⟩,he⟩
    have hz0 : pt z=pt 0 := hFi (hPsub ⟨z,hz,rfl⟩)
      ⟨0,cdisk_sub_closure hr ⟨by simp,by simpa using hr.le⟩,rfl⟩ (he.trans hF0.symm)
    have hz' := OnePoint.coe_injective hz0
    exact hε.not_ge (by simpa [hz'] using hz.2)
  have hnear : (F '' (pt '' closure (halfDisk r))) ∩ (F '' (pt '' A))ᶜ∈𝓝[closure half] pole :=
    Filter.inter_mem hN (mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hnot))
  refine Filter.mem_of_superset hnear ?_
  rintro q ⟨⟨x,⟨z,hz,rfl⟩,rfl⟩,hn⟩
  have hzbar : z∈cdisk r := by
    have hp : pt z∈closure (pt '' halfDisk r) :=
      image_closure_subset_closure_image OnePoint.continuous_coe ⟨z,hz,rfl⟩
    rw [closure_semi hr] at hp
    obtain ⟨u,hu,he⟩ := hp
    exact OnePoint.coe_injective he ▸ hu
  have hzε : ‖z‖<ε := by
    by_contra! hnε
    exact hn ⟨pt z,⟨z,⟨hzbar,hnε⟩,rfl⟩,rfl⟩
  exact ⟨pt z,⟨z,cdisk_sub_closure hε ⟨hzbar.1,hzε.le⟩,rfl⟩,rfl⟩

end IGBlueprint.Lib.N62_4
