import IGBlueprint.RealReadings
import IGBlueprint.Lib.N59_2FiniteHydro
import IGBlueprint.Lib.N59_2FiberUnique

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Function
namespace IGBlueprint.Lib.N59_2
open InteractingSLE

/-- The actual map-out and compactified hydro chart are mutual inverses
on the finite exterior. -/
theorem finite_hydro_inverse {A : Curve} (h0 : ∃ x : ℝ,A.start=realPt x)
    (ha : A.trace⊆closure half\{pole}) :
    (∀ z∈H,A.halfCut.g 1 (localCoord A.hydroChart z)=z) ∧
    (∀ z∈A.halfCut.exterior 1,A.hydroChart (pt (A.halfCut.g 1 z))=pt z) := by
  obtain ⟨hc,hc0,hch⟩ := finite_halfCut_properties h0 ha
  have hK : IsHPHull (fillH (A.halfCut.track 1)) := Hydro.isHPHull_fillH_track hc.continuousOn hc0.le
  have hf := finite_halfCut_hydro h0 ha
  have hg := finite_halfCut_mapOut h0 ha
  have hInv := (Hydro.isHydro_unique hK (finite_halfCut_exterior h0 ha) hf).2 _ hg
  refine ⟨hInv,?_⟩
  intro z hz
  obtain ⟨v,hv,hvEq⟩ := hf.1.1.2.2.1.surjOn (show pt z∈pt '' A.halfCut.exterior 1 from ⟨z,hz,rfl⟩)
  obtain ⟨w,hw,rfl⟩ := hv
  have he : localCoord A.hydroChart w=z := Hydro.localCoord_pt hvEq
  rw [←he,hInv w hw]
  rw [he]
  exact hvEq

/-- A real boundary value of the compactified hydro chart cannot lie
in the actual open exterior. -/
theorem finite_hydro_real_not_exterior {A : Curve} (h0 : ∃ y : ℝ,A.start=realPt y)
    (ha : A.trace⊆closure half\{pole}) (x : ℝ) :
    A.hydroChart (realPt x)∉pt '' A.halfCut.exterior 1 := by
  rintro ⟨p,hp,he⟩
  let f := localCoord A.hydroChart
  let g := A.halfCut.g 1
  have hf := finite_halfCut_hydro h0 ha
  have hfc := Hydro.isConformalBijection_localCoord hf.1.1
  have hg := finite_halfCut_mapOut h0 ha
  have hE := finite_halfCut_exterior h0 ha
  have hp' : p∈H\fillH (A.halfCut.track 1) := hE ▸ hp
  have hgp : g p∈H := hg.1.2.mapsTo hp'
  have hx : realPt x∈closure half := (N4_5B.realPt_mem_frontier x).1
  have hc : Tendsto (A.hydroChart ∘ pt) (𝓝[H] (x:ℂ)) (𝓝 (pt p)) := by
    have hpt : Tendsto pt (𝓝[H] (x:ℂ)) (𝓝[closure half] (realPt x)) := tendsto_nhdsWithin_iff.2
      ⟨OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        mem_of_superset self_mem_nhdsWithin (fun z hz => subset_closure ⟨z,hz,rfl⟩)⟩
    have h := (hf.1.2 _ hx).tendsto.comp hpt
    rwa [←he] at h
  have hflim : Tendsto f (𝓝[H] (x:ℂ)) (𝓝 p) :=
    (N4_5.continuousAt_value (OnePoint.coe_ne_infty p)).tendsto.comp hc
  have hglim : Tendsto (g ∘ f) (𝓝[H] (x:ℂ)) (𝓝 (g p)) := by
    apply (show ContinuousWithinAt g (A.halfCut.exterior 1) p from by rw [hE]; exact hg.1.1.continuousOn p hp').tendsto.comp
    exact tendsto_nhdsWithin_iff.2 ⟨hflim,mem_of_superset self_mem_nhdsWithin hfc.2.mapsTo⟩
  have hEq : g ∘ f =ᶠ[𝓝[H] (x:ℂ)] id := mem_of_superset self_mem_nhdsWithin (finite_hydro_inverse h0 ha).1
  haveI : NeBot (𝓝[H] (x:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (N29_3E.real_mem_closure_H x)
  have he' : g p=(x:ℂ) := tendsto_nhds_unique (hglim.congr' hEq) nhdsWithin_le_nhds
  rw [he'] at hgp
  simpa [H,QuantumZipper.H] using hgp

/-- At a fresh finite tip every approach through the old exterior has
inverse chart coordinate converging to the unique real driver. -/
theorem fresh_hydro_approach {A : Curve} (h0 : ∃ y : ℝ,A.start=realPt y)
    {x : ℝ} (hx : A.freshChart x) :
    Tendsto (A.halfCut.g 1) (𝓝[A.halfCut.exterior 1] (value A.finish)) (𝓝 (x:ℂ)) := by
  let E := A.halfCut.exterior 1
  let f := A.hydroChart
  let g : ℂ→Sph := pt ∘ A.halfCut.g 1
  let l := 𝓝[E] (value A.finish)
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hfin : A.finish≠pole := by obtain ⟨z,hz,he⟩ := hx.1.2.1; rw [←he]; exact OnePoint.coe_ne_infty z
  have hpt : pt (value A.finish)=A.finish := N4_5.pt_value' hfin
  have hE : E=H\fillH (A.halfCut.track 1) := finite_halfCut_exterior h0 hx.1.1
  have hgm : MapsTo g E half := by
    intro z hz
    have hz' : z∈H\fillH (A.halfCut.track 1) := hE ▸ hz
    exact ⟨_,(finite_halfCut_mapOut h0 hx.1.1).1.2.mapsTo hz',rfl⟩
  have hgf := (finite_hydro_inverse h0 hx.1.1).2
  have hlim : Tendsto (f ∘ g) l (𝓝 A.finish) := by
    rw [←hpt]
    apply (OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hgf z hz).symm
  have htipE : A.finish∉pt '' E := by
    rintro ⟨z,hz,he⟩
    have hmem : z∈A.halfCut.track 1 := by
      refine ⟨1,⟨zero_le,le_rfl⟩,?_⟩
      change value A.finish=z
      rw [←he]; rfl
    rw [hE] at hz
    exact hz.2 ⟨hz.1,Or.inl (subset_closure hmem)⟩
  have hgLim : Tendsto g l (𝓝 (realPt x)) := by
    refine hK.tendsto_nhds_of_unique_mapClusterPt (mem_of_superset self_mem_nhdsWithin (hgm.mono_right subset_closure)) ?_
    intro z hz hcl
    have hle : 𝓝 z ⊓ map g l ≤ 𝓝[closure half] z :=
      le_inf inf_le_left (inf_le_right.trans (le_principal_iff.mpr (mem_map.mpr
        (mem_of_superset self_mem_nhdsWithin (hgm.mono_right subset_closure)))))
    haveI : NeBot (𝓝 z ⊓ map g l) := hcl
    have he : f z=A.finish := tendsto_nhds_unique ((hx.2.1.1.2 z hz).mono_left hle)
      ((tendsto_map'_iff.mpr hlim).mono_left inf_le_right)
    have hzR : z∈frontier half := by
      rw [N1_1.isOpen_half.frontier_eq]
      exact ⟨hz,fun h => htipE (he ▸ hx.2.1.1.1.2.2.1.mapsTo h)⟩
    have hzfin : z≠pole := by intro h; rw [h] at he; change A.hydroChart pole=A.finish at he; rw [hx.2.1.2.1] at he; exact hfin he.symm
    obtain ⟨y,hy⟩ := (N17_2Far.frontier_half_cases hzR).resolve_left hzfin
    rw [hy] at he
    rw [hy,hx.2.2.2 y he]
    rfl
  have hh := (N4_5.continuousAt_value (p:=realPt x) (OnePoint.coe_ne_infty (x:ℂ))).tendsto.comp hgLim
  change Tendsto (value ∘ g) l (𝓝 (x:ℂ))
  exact hh

end IGBlueprint.Lib.N59_2
