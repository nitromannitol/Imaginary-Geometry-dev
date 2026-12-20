import IGBlueprint.Lib.N59_2FreshFromBasis
import IGBlueprint.Lib.N59_2LocalSlitBasis

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- A connected local slit basis in finite-plane coordinates suffices
for the spherical compactification and thus for the fresh driver. -/
theorem freshChart_of_planar_slit {A : Curve} (h0 : ∃ x : ℝ,A.start=realPt x)
    (ha : A.exposedTip) (F : ℂ ≃ₜ ℂ) (hp : F 0=value A.finish) {r : ℝ} (hr : 0<r)
    (hH : F '' ball 0 r⊆H)
    (hflat : F ⁻¹' (A.halfCut.track 1)∩ball 0 r=(Complex.ofReal '' Iic (0:ℝ))∩ball 0 r)
    (haccess : value A.finish∈closure (H\fillH (A.halfCut.track 1))) :
    ∃ x : ℝ,A.freshChart x := by
  have hfin : A.finish≠pole := by obtain ⟨z,hz,he⟩ := ha.2.1; rw [←he]; exact OnePoint.coe_ne_infty z
  have he : pt (value A.finish)=A.finish := N4_5.pt_value' hfin
  obtain ⟨hc,hc0,hch⟩ := finite_halfCut_properties h0 ha.1
  have htrack : IsClosed (A.halfCut.track 1) := (N29_3.isCompact_image hc 1).isClosed
  have hE := finite_halfCut_exterior h0 ha.1
  rw [←hE] at haccess
  refine freshChart_of_exterior_basis h0 ha (he ▸ OnePoint.continuous_coe.continuousAt.continuousWithinAt.mem_closure_image haccess) ?_
  intro N hN hpN
  have hNp : value A.finish∈pt ⁻¹' N := by change pt (value A.finish)∈N; rwa [he]
  obtain ⟨M,hMo,hMp,hMs,hconn⟩ := local_slit_exterior_basis htrack F hp hr hH hflat
    (hE ▸ haccess) (pt ⁻¹' N) (hN.preimage OnePoint.continuous_coe) hNp
  refine ⟨pt '' M,OnePoint.isOpenEmbedding_coe.isOpenMap M hMo,⟨value A.finish,hMp,he⟩,image_subset_iff.2 hMs,?_⟩
  change IsPreconnected (OnePoint.some '' A.halfCut.exterior 1 ∩ OnePoint.some '' M)
  rw [←Set.image_inter OnePoint.coe_injective]
  rw [hE]
  exact hconn.image pt OnePoint.continuous_coe.continuousOn

end IGBlueprint.Lib.N59_2
