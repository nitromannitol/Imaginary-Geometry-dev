import InteractingSLE.Foundations.Topology.PathComplement
import IGBlueprint.Lib.N4_6ComponentLive
import IGBlueprint.Lib.N62_4BoundaryIm

set_option autoImplicit false
noncomputable section
open Set Topology Filter
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE
open QuantumZipper (fwdHull fwdMap fwdMapInv)

/-- A connected image avoiding the actual finite stopped track lies in
the live Loewner domain as soon as one point has a live access. -/
theorem connected_image_live {a : Stage} (hg : a.generated)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞)<a.life)
    {U : Set ℂ} {F : ℂ → ℂ} (hU : IsPreconnected U)
    (hF : ContinuousOn F U) (hm : MapsTo F U (QuantumZipper.H \ a.track t))
    {z₀ : ℂ} (hz₀ : z₀∈U) (hlive : F z₀∈QuantumZipper.H \ fwdHull a.toDrive.realDriver t) :
    MapsTo F U (QuantumZipper.H \ fwdHull a.toDrive.realDriver t) := by
  let S := QuantumZipper.H \ closure (a.track t)
  have htrack : IsCompact (a.track t) :=
    isCompact_Icc.image (N2_5.continuous_eta_of_generated hg)
  have hm' : MapsTo F U S := by
    simpa [S,htrack.isClosed.closure_eq] using hm
  have hpre := hU.image F hF
  have hsub := hpre.subset_connectedComponentIn
    (show F z₀∈F '' U from ⟨z₀,hz₀,rfl⟩) (image_subset_iff.2 hm')
  have hfill : fwdHull a.toDrive.realDriver t = fillH (a.track t) :=
    Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 ht
  intro z hz
  have hS := hm' hz
  refine ⟨hS.1,?_⟩
  rw [hfill]
  rintro ⟨-,hcl|hbd⟩
  · exact hS.2 hcl
  · have he : connectedComponentIn S (F z₀)=connectedComponentIn S (F z) :=
      connectedComponentIn_eq (hsub ⟨z,hz,rfl⟩)
    exact hlive.2 (hfill.symm ▸ ⟨(hm' hz₀).1,Or.inr (he.symm ▸ hbd)⟩)

/-- A finite boundary value of the actual inverse stopped chart lies on
the real axis or on the actual stopped track. -/
theorem zip_boundary_real_or_track {a : Stage} (hg : a.generated)
    (hW : Continuous a.W) (h0 : a.W 0=0) {t : ℝ≥0}
    (ht0 : 0<t) (ht : (t : ℝ≥0∞)<a.life) {y : ℝ} {x : ℂ}
    (he : a.zipChart t (realPt y)=pt x) :
    x.im=0 ∨ x∈a.track t := by
  obtain ⟨r,V,γ,hr,hV,hV0,hγ,hVE,hγE⟩ :=
    N4_6Zip.exists_global_prefix hg hW h0 ht
  have hZ := N4_6PostPhys.zipChart_geom hg hW h0 ht0 ht
  have hy : realPt y∈closure half := N1_1.pt_mem_cl (by simp)
  have hW' : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have h0' : a.toDrive.realDriver 0=0 := by simpa [Drive.realDriver] using h0
  let U := QuantumZipper.H \ fwdHull a.toDrive.realDriver t
  have hx : x∈closure U := by
    have hyt : Tendsto (fun z : ℂ=>a.zipChart t (pt z)) (𝓝[QuantumZipper.H] (y:ℂ)) (𝓝 (pt x)) := by
      rw [←he]
      apply (hZ.1 _ hy).tendsto.comp
      exact tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz=>N1_1.pt_mem_cl (le_of_lt (show 0<z.im from hz))⟩
    have hv := (N4_5.continuousAt_value (OnePoint.coe_ne_infty x)).tendsto.comp hyt
    have hl : Tendsto (a.unzip t) (𝓝[QuantumZipper.H] (y:ℂ)) (𝓝 x) := by
      refine hv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      change value (a.zipChart t (pt z))=a.unzip t z
      rw [hZ.2.2.1 z hz,N4_1.value_pt]
    have hycl : (y:ℂ)∈closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; simp [QuantumZipper.Hbar]
    haveI : (𝓝[QuantumZipper.H] (y:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hycl
    apply mem_closure_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with z hz
    change fwdMapInv a.toDrive.realDriver t z∈QuantumZipper.H \ fwdHull a.toDrive.realDriver t
    rw [←QuantumZipper.RS.image_fwdMapInv_H hW' h0' t.coe_nonneg]
    exact mem_image_of_mem _ hz
  have hn : x∉U := by
    intro h
    have h' := h
    change x∈QuantumZipper.H \ fwdHull a.toDrive.realDriver t at h'
    rw [←QuantumZipper.RS.image_fwdMapInv_H hW' h0' t.coe_nonneg] at h'
    obtain ⟨z,hz,hzx⟩ := h'
    have he' : a.zipChart t (realPt y)=a.zipChart t (pt z) := by
      rw [he,hZ.2.2.1 z hz]
      exact congrArg pt hzx.symm
    have hh := N4_6Zip.zipChart_unique_interior ht0 hγ hV hV0 hr hVE
      (show pt z∈half from ⟨z,hz,rfl⟩) hy he'
    have hh' : (y:ℂ)=z := OnePoint.coe_injective hh
    exact (not_lt_of_ge (by simp [←hh'] : z.im≤0)) hz
  have hfill : fwdHull a.toDrive.realDriver t=fillH (a.track t) :=
    Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 ht
  have htrack : IsCompact (a.track t) := isCompact_Icc.image (N2_5.continuous_eta_of_generated hg)
  have hfr : x∈frontier (QuantumZipper.H \ fillH (a.track t)) := by
    rw [(isOpen_H_diff_fillH htrack.isBounded).frontier_eq]
    exact ⟨by simpa [U,hfill] using hx,by simpa [U,hfill] using hn⟩
  rcases frontier_H_diff_fillH_subset htrack.isBounded hfr with h|h
  · exact Or.inl h
  · exact Or.inr (htrack.isClosed.closure_eq ▸ h)

end IGBlueprint.Lib.N62_4
