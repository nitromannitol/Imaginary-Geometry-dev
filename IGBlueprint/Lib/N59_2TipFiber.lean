import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false
open Set Filter Topology
namespace IGBlueprint.Lib.N59_2

/-- At a point with arbitrarily small connected interior neighborhoods,
the fiber of a continuous compactification of a homeomorphism is connected. -/
theorem boundary_fiber_preconnected {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {K S : Set X} {D : Set Y} {f : X→Y} {g : Y→X} {p : Y}
    (hK : IsCompact K) (hS : S⊆K) (hD : K⊆closure S)
    (hf : ContinuousOn f K) (hg : ContinuousOn g D)
    (hbij : BijOn f S D) (hInv : LeftInvOn g f S)
    (hlocal : ∀ N : Set Y, IsOpen N → p∈N → ∃ M, IsOpen M ∧ p∈M ∧ M⊆N ∧ IsPreconnected (D∩M)) :
    IsPreconnected (K∩f ⁻¹' {p}) := by
  let B := K∩f ⁻¹' {p}
  intro U V hU hV hcover hBU hBV
  by_contra hdis
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hbc : IsCompact B := by
    have hpclosed : IsClosed ((fun x : K => f x) ⁻¹' ({p}:Set Y)) :=
      isClosed_singleton.preimage hf.domRestrict
    have he : Subtype.val '' ((fun x : K => f x) ⁻¹' ({p}:Set Y))=B := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.2,hy⟩
      · rintro ⟨hx,hy⟩
        exact ⟨⟨x,hx⟩,hy,rfl⟩
    rw [←he]
    exact hpclosed.isCompact.image continuous_subtype_val
  have hBUeq : B∩U=B\V := by
    ext x
    constructor
    · rintro ⟨hx,hu⟩
      exact ⟨hx,fun hv => hdis ⟨x,hx,hu,hv⟩⟩
    · rintro ⟨hx,hv⟩
      exact ⟨hx,(hcover hx).resolve_right hv⟩
  have hBVeq : B∩V=B\U := by
    ext x
    constructor
    · rintro ⟨hx,hv⟩
      exact ⟨hx,fun hu => hdis ⟨x,hx,hu,hv⟩⟩
    · rintro ⟨hx,hu⟩
      exact ⟨hx,(hcover hx).resolve_left hu⟩
  have hBUc : IsCompact (B∩U) := hBUeq ▸ hbc.diff hV
  have hBVc : IsCompact (B∩V) := hBVeq ▸ hbc.diff hU
  have hUVdis : Disjoint (B∩U) (B∩V) := disjoint_left.2 (fun x hx hy => hdis ⟨x,hx.1,hx.2,hy.2⟩)
  obtain ⟨U',V',hU',hV',hUU',hVV',hsep⟩ := SeparatedNhds.of_isCompact_isCompact hBUc hBVc hUVdis
  have hcover' : B⊆U'∪V' := by
    intro x hx
    exact (hcover hx).elim (fun hu => Or.inl (hUU' ⟨hx,hu⟩)) (fun hv => Or.inr (hVV' ⟨hx,hv⟩))
  have hF : IsCompact (K\(U'∪V')) := hK.diff (hU'.union hV')
  -- Avoidance of the finite closed complement by a small target neighborhood.
  have hclosed : IsClosed (f '' (K\(U'∪V'))) :=
    (hF.image_of_continuousOn (hf.mono diff_subset)).isClosed
  have hp : p∈(f '' (K\(U'∪V')))ᶜ := by
    rintro ⟨x,⟨hx,hxUV⟩,he⟩
    exact hxUV (hcover' ⟨hx,he⟩)
  obtain ⟨M,hM,hpM,hsub,hconn⟩ := hlocal _ hclosed.isOpen_compl hp
  let E := S∩f ⁻¹' M
  have hEq : g '' (D∩M)=E := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hyM⟩,rfl⟩
      obtain ⟨z,hz,rfl⟩ := hbij.surjOn hy
      rw [hInv hz]
      exact ⟨hz,hyM⟩
    · rintro ⟨hx,hxM⟩
      exact ⟨f x,⟨hbij.mapsTo hx,hxM⟩,hInv hx⟩
  have hE : IsPreconnected E := hEq ▸ hconn.image g (hg.mono inter_subset_left)
  have hEcover : E⊆U'∪V' := by
    intro x hx
    by_contra h
    exact hsub hx.2 ⟨x,⟨hS hx.1,h⟩,rfl⟩
  have hnear {W : Set X} (hW : IsOpen W) (hBW : (B∩W).Nonempty) :
      (E∩W).Nonempty := by
    obtain ⟨x,⟨hx,hxp⟩,hxW⟩ := hBW
    have hxM : f x∈M := hxp ▸ hpM
    have hnhd : f ⁻¹' M∈𝓝[K] x := (hf x hx).preimage_mem_nhdsWithin (hM.mem_nhds hxM)
    have hSx : x∈closure S := hD hx
    have hpre : f ⁻¹' M∈𝓝[S] x := nhdsWithin_mono _ hS hnhd
    have hWmem : W∈𝓝[S] x := nhdsWithin_le_nhds (hW.mem_nhds hxW)
    haveI : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hSx
    have hmem : ∀ᶠ y in 𝓝[S] x,y∈S := self_mem_nhdsWithin
    obtain ⟨y,⟨hyS,hyM⟩,hyW⟩ := ((hmem.and hpre).and hWmem).exists
    exact ⟨y,⟨hyS,hyM⟩,hyW⟩
  have hBU' : (B∩U').Nonempty := by
    obtain ⟨x,hx⟩ := hBU
    exact ⟨x,hx.1,hUU' hx⟩
  have hBV' : (B∩V').Nonempty := by
    obtain ⟨x,hx⟩ := hBV
    exact ⟨x,hx.1,hVV' hx⟩
  obtain ⟨x,hxE,hxUV⟩ := hE U' V' hU' hV' hEcover (hnear hU' hBU') (hnear hV' hBV')
  exact (disjoint_left.1 hsep hxUV.1 hxUV.2)

end IGBlueprint.Lib.N59_2
