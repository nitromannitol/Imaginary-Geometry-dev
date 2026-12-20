import IGBlueprint.Lib.N4_6PostPhys
import IGBlueprint.Lib.N4_6PhysicalConformal

/-! A receiving component selected by a genuine post-stop access is inside
the unbounded Loewner domain. All nearby real points of the post-stop chart
land outside that component, as required for the reflected disk collar. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ComponentLive

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6Component IGBlueprint.Lib.N4_6PostPhys
open IGBlueprint.Lib.N4_6Zip
open QuantumZipper (fwdMapInv fwdHull Hbar)

/-- A physical local component meeting the current unbounded domain is
entirely contained in it in the ambient coordinates. -/
theorem component_maps_live {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {V : Set ℂ} (hV : V ⊆ points C.inside)
    {a : Stage} (hg : a.generated) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    {p z₀ : ℂ} (hz₀ : z₀ ∈ connectedComponentIn (localOff V A (a.segment t)) p)
    (hlive : localCoord A.f z₀ ∈ H \ fwdHull a.toDrive.realDriver t) :
    MapsTo (localCoord A.f) (connectedComponentIn (localOff V A (a.segment t)) p)
      (H \ fwdHull a.toDrive.realDriver t) := by
  let U := connectedComponentIn (localOff V A (a.segment t)) p
  let f := localCoord A.f
  let S := H \ closure (a.track t)
  have hU : U ⊆ points C.inside := (connectedComponentIn_subset _ _).trans (inter_subset_left.trans hV)
  have hAc := N2_5.continuous_eta_of_generated hg
  have htrack : IsCompact (a.track t) := isCompact_Icc.image hAc
  have hpt (z : ℂ) (hz : z ∈ U) : pt (f z) = A.f (pt z) :=
    N4_5.pt_value' (fun he => hA.2.2.2.2.1 ⟨pt z,subset_closure ⟨z,hU hz,rfl⟩,he⟩)
  have hmap : MapsTo f U S := by
    intro z hz
    obtain ⟨w,hw,hwe⟩ := hA.2.2.2.1 (show pt z ∈ onSphere C.inside from ⟨z,hU hz,rfl⟩)
    have he : f z = w := OnePoint.coe_injective ((hpt z hz).trans hwe.symm)
    refine ⟨he ▸ hw,?_⟩
    intro hf
    have hf' : A.f (pt z) ∈ (a.segment t).trace := by
      rw [← hpt z hz,IGBlueprint.Lib.N4_6PrefixGeom.trace_segment_generated hg]
      exact ⟨f z,htrack.isClosed.closure_eq ▸ hf,rfl⟩
    exact (connectedComponentIn_subset _ _ hz).2 hf'
  have hFpre : IsPreconnected (f '' U) := isPreconnected_connectedComponentIn.image f
    (hA.2.2.2.2.2.1.continuousOn.mono hU)
  have hFsub := hFpre.subset_connectedComponentIn (show f z₀ ∈ f '' U from ⟨z₀,hz₀,rfl⟩)
    (image_subset_iff.2 hmap)
  have hfill : fwdHull a.toDrive.realDriver t = fillH (a.track t) :=
    Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 ht
  intro z hz
  have hzS := hmap hz
  refine ⟨hzS.1,?_⟩
  rw [hfill]
  rintro ⟨-,hcl | hbd⟩
  · exact hzS.2 hcl
  · have he : connectedComponentIn S (f z₀) = connectedComponentIn S (f z) :=
      connectedComponentIn_eq (hFsub ⟨z,hz,rfl⟩)
    exact hlive.2 (hfill.symm ▸ ⟨(hmap hz₀).1,Or.inr (he.symm ▸ hbd)⟩)

/-- Each real point of a reflected post-stop collar is mapped to the boundary
of the receiving component, never into its interior. -/
theorem postPhys_real_outside {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    {U : Set ℂ} (hmap : MapsTo (localCoord A.f) U (H \ fwdHull a.toDrive.realDriver t))
    {p : ℝ} (he : A.f (pt (postPhys C A a t p)) = a.zipChart t (realPt p))
    (hfinite : A.f (pt (postPhys C A a t p)) ≠ pole) : postPhys C A a t p ∉ U := by
  intro hp
  obtain ⟨r,V,γ,hr,hV,hV0,hγ,hVE,hγE⟩ := exists_global_prefix hg hW h0 ht
  have hZ := zipChart_geom hg hW h0 ht0 ht
  have hmem := hmap hp
  let W := a.W ∘ Real.toNNReal
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0 = 0 := by simpa [W] using h0
  change localCoord A.f (postPhys C A a t p) ∈ QuantumZipper.H \ fwdHull W t at hmem
  rw [← QuantumZipper.RS.image_fwdMapInv_H hW' hW0 t.coe_nonneg] at hmem
  obtain ⟨z,hz,hze⟩ := hmem
  have hh : a.zipChart t (realPt p) = a.zipChart t (pt z) := by
    rw [← he,← N4_5.pt_value' hfinite,hZ.2.2.1 z hz]
    exact congrArg pt hze.symm
  have hpcl : realPt p ∈ closure half := IGBlueprint.Lib.N1_1.pt_mem_cl (by simp)
  have heq := zipChart_unique_interior ht0 hγ hV hV0 hr hVE (show pt z ∈ half from ⟨z,hz,rfl⟩) hpcl hh
  have hreal : (p : ℂ) = z := OnePoint.coe_injective heq
  rw [← hreal] at hz
  change 0 < (p : ℂ).im at hz
  simp at hz

end IGBlueprint.Lib.N4_6ComponentLive
