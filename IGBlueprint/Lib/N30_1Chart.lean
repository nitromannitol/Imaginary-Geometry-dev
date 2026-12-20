import IGBlueprint.Lib.N30_1Approach
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-! Boundary coordinates of extended charts between bounded plane regions. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1Chart

/-- A bounded planar closure stays in the finite chart of the sphere. -/
theorem closure_pt_image {S : Set ℂ} (hS : IsCompact (closure S)) :
    closure (pt '' S) = pt '' closure S :=
  (closure_minimal (image_mono subset_closure) (hS.image OnePoint.continuous_coe).isClosed).antisymm
    (image_closure_subset_closure_image OnePoint.continuous_coe)

/-- Taking the frontier commutes with inclusion of an open bounded set in the sphere. -/
theorem frontier_pt_image {S : Set ℂ} (hO : IsOpen S) (hS : IsCompact (closure S)) :
    frontier (pt '' S) = pt '' frontier S := by
  have hopen : IsOpen (pt '' S) := OnePoint.isOpenMap_coe _ hO
  rw [hopen.frontier_eq, closure_pt_image hS, hO.frontier_eq]
  exact (Set.image_sdiff OnePoint.coe_injective _ _).symm

/-- An extended spherical chart with bounded plane image can be read in plane coordinates
throughout the closure of its source. -/
theorem coordinate_data {F : SphereMap} {O A : Set ℂ} (hF : Extended F (pt '' O) (pt '' A))
    (hK : IsCompact (closure A)) :
    MapsTo (localCoord F) (closure O) (closure A) ∧ ContinuousOn (localCoord F) (closure O) ∧
      BijOn (localCoord F) O A ∧ DifferentiableOn ℂ (localCoord F) O := by
  have hpt : MapsTo pt (closure O) (closure (pt '' O)) := fun z hz =>
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩
  have hFmaps : MapsTo F (closure (pt '' O)) (pt '' closure A) := by
    have h := hF.1.2.2.1.mapsTo.closure_of_continuousOn hF.2
    rw [closure_pt_image hK] at h
    exact h
  have hcoord : ∀ z ∈ closure O, pt (localCoord F z) = F (pt z) := by
    intro z hz
    obtain ⟨w, -, hw⟩ := hFmaps (hpt hz)
    simp [localCoord, ← hw, N30_1Approach.value_pt]
  have hmap : MapsTo (localCoord F) (closure O) (closure A) := by
    intro z hz
    obtain ⟨w, hw, hEq⟩ := hFmaps (hpt hz)
    exact OnePoint.coe_injective ((hcoord z hz).trans hEq.symm) ▸ hw
  refine ⟨hmap, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    have hFz : F (pt z) ≠ pole := by rw [← hcoord z hz]; exact N30_1Approach.pt_ne_pole _
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := F ∘ pt)
      (N30_1Approach.continuousAt_value hFz)
      ((hF.2 _ (hpt hz)).comp OnePoint.continuous_coe.continuousWithinAt hpt)
  · intro z hz
    obtain ⟨w, hw, hEq⟩ := hF.1.2.2.1.mapsTo (mem_image_of_mem pt hz)
    exact OnePoint.coe_injective ((hcoord z (subset_closure hz)).trans hEq.symm) ▸ hw
  · intro z hz w hw he
    apply OnePoint.coe_injective
    apply hF.1.2.2.1.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hw)
    rw [← hcoord z (subset_closure hz), ← hcoord w (subset_closure hw), he]
  · intro w hw
    obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hF.1.2.2.1.surjOn (mem_image_of_mem pt hw)
    exact ⟨z, hz, OnePoint.coe_injective ((hcoord z (subset_closure hz)).trans he)⟩
  · intro z hz
    have hFz : F (pt z) ≠ pole := by
      rw [← hcoord z (subset_closure hz)]; exact N30_1Approach.pt_ne_pole _
    exact (hF.1.2.2.2.2 z (mem_image_of_mem pt hz) hFz).differentiableWithinAt

/-- A boundary value of an extended chart lies in the target frontier. An interior value
would have a continuous inverse and send the approach to an interior source point. -/
theorem mapsTo_frontier {F : SphereMap} {O A : Set ℂ} (hF : Extended F (pt '' O) (pt '' A))
    (hO : IsOpen O) (hA : IsOpen A) (hK : IsCompact (closure A)) :
    MapsTo (localCoord F) (frontier O) (frontier A) := by
  obtain ⟨hc, hcont, hbij, hd⟩ := coordinate_data hF hK
  let f := localCoord F
  let g := QuantumZipper.CA.univalentOPH hO hd hbij.injOn
  intro x hx
  have hxcl := frontier_subset_closure hx
  refine ⟨hc hxcl, ?_⟩
  rw [hA.interior_eq]
  intro hxA
  have hxg : f x ∈ g.target := by
    change f x ∈ f '' O
    rwa [hbij.image_eq]
  have hfx : ContinuousWithinAt f O x := (hcont x hxcl).mono subset_closure
  have hlim : Tendsto (g.symm ∘ f) (𝓝[O] x) (𝓝 (g.symm (f x))) :=
    (g.symm.continuousOn.continuousAt (g.open_target.mem_nhds hxg)).tendsto.comp hfx.tendsto
  have heq : (g.symm ∘ f) =ᶠ[𝓝[O] x] id := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact g.left_inv hz
  have : NeBot (𝓝[O] x) := mem_closure_iff_nhdsWithin_neBot.mp hxcl
  have hx' := tendsto_nhds_unique (hlim.congr' heq) (nhdsWithin_le_nhds (s := O) (a := x))
  have hm : g.symm (f x) ∈ O := g.map_target hxg
  exact hx.2 (hO.interior_eq.symm ▸ (hx' ▸ hm))

end IGBlueprint.Lib.N30_1Chart
