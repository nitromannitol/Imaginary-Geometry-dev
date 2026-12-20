import IGBlueprint.Lib.N62_4Sector
import IGBlueprint.Lib.N62_4CommonProbe
import IGBlueprint.Lib.N62_4TerminalRefine

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N62_4

/-- Every relative neighborhood of the target contains the full closed
upper exterior of a sufficiently large finite disk. -/
theorem exists_exterior_collar {E : Set Sph} (hE : E∈𝓝[closure half] pole) :
    ∃ R : ℝ,0<R ∧ closure half \ (pt '' closedBall (0:ℂ) R)⊆E := by
  obtain ⟨V,hV,hVE⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hE
  obtain ⟨O,hOV,hOo,hp⟩ := mem_nhds_iff.1 hV
  have hOc : IsCompact Oᶜ := hOo.isClosed_compl.isCompact
  have hval : ContinuousOn value Oᶜ := fun z hz=>(N4_5.continuousAt_value (fun he=>by subst z; exact hz hp)).continuousWithinAt
  obtain ⟨R,hR⟩ := (hOc.image_of_continuousOn hval).isBounded.subset_closedBall (0:ℂ)
  refine ⟨max R 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro z hz
  apply hVE
  refine ⟨hOV ?_,hz.1⟩
  by_contra h
  have hnp : z≠pole := fun he=>h (he.symm ▸ hp)
  have hbound := hR (mem_image_of_mem value h)
  exact hz.2 ⟨value z,closedBall_subset_closedBall (le_max_left _ _) hbound,N4_5.pt_value' hnp⟩

/-- Once two far probes agree in the original comparison coordinate, the
shared terminal suffix of the two holders is carried in the actual sector
images. -/
theorem sector_holder_tails {c d p q : Curve} (hc : c.Simple) (hd : d.Simple)
    (hp : p.Simple) (hq : q.Simple) (hm₁ : mergesAfter 0 c p) (hm₂ : mergesAfter 0 d q)
    {F G : SphereMap} {r : ℝ}
    (hFc : ContinuousOn F (pt '' closure (halfDisk r)))
    (hGc : ContinuousOn G (pt '' closure (halfDisk r)))
    (hFi : InjOn F (pt '' closure (halfDisk r))) (hGi : InjOn G (pt '' closure (halfDisk r)))
    (hpt : p.trace⊆F '' (pt '' closure (halfDisk r)))
    (hqt : q.trace⊆G '' (pt '' closure (halfDisk r)))
    (he : p.map (InverseOn F (pt '' closure (halfDisk r))) =
      q.map (InverseOn G (pt '' closure (halfDisk r)))) :
    ∃ u∈Ioo (0:ℝ) 1,∃ v∈Ioo (0:ℝ) 1,
      (c.part u 1).trace⊆F '' (pt '' closure (halfDisk r)) ∧
      (d.part v 1).trace⊆G '' (pt '' closure (halfDisk r)) ∧
      (c.part u 1).map (InverseOn F (pt '' closure (halfDisk r))) =
      (d.part v 1).map (InverseOn G (pt '' closure (halfDisk r))) := by
  have hI {D : SphereMap} {z z' : Sph}
      (hz : z∈D '' (pt '' closure (halfDisk r))) (hz' : z'∈D '' (pt '' closure (halfDisk r)))
      (h : InverseOn D (pt '' closure (halfDisk r)) z=InverseOn D (pt '' closure (halfDisk r)) z') : z=z' := by
    rw [←(inv_spec hz).2,←(inv_spec hz').2,h]
  obtain ⟨u,hu,v,hv,hcT,hdT,hEq⟩ := holder_tails_of_probe_agreement hc hd hp hq hm₁ hm₂
    ((continuousOn_inv hFc hFi).mono hpt) (fun z hz z' hz' he=>hI (hpt hz) (hpt hz') he)
    ((continuousOn_inv hGc hGi).mono hqt) (fun z hz z' hz' he=>hI (hqt hz) (hqt hz') he) he
  exact ⟨u,hu,v,hv,hcT.trans hpt,hdT.trans hqt,hEq⟩

end IGBlueprint.Lib.N62_4
