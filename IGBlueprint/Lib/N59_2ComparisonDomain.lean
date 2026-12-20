import IGBlueprint.Lib.N59_2FreshApproach
import IGBlueprint.Lib.N59_2CoverNeighborhood
import IGBlueprint.Lib.N59_2ComparisonLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- The open physical comparison set is restricted to the two actual
unbounded exteriors and the injective cover neighborhood. -/
def joinedPhysicalDomain (A B : Curve) (u : ℂ) (N : Set Sph) : Set ℂ :=
  A.halfCut.exterior 1 ∩ pt ⁻¹' N ∩ localCoord (coverOut u) ⁻¹' B.halfCut.exterior 1

/-- Source hydro coordinates of the open physical comparison set. -/
def joinedSourceDomain (A B : Curve) (u : ℂ) (N : Set Sph) : Set ℂ :=
  H ∩ localCoord A.hydroChart ⁻¹' joinedPhysicalDomain A B u N

/-- The comparison chart on its open source domain. -/
def joinedHydroComparison (A B : Curve) (u : ℂ) : ℂ→ℂ :=
  B.halfCut.g 1 ∘ localCoord (coverOut u) ∘ localCoord A.hydroChart

/-- The actual source comparison domain is open, is mapped bijectively
onto the physical comparison set by the inverse hydro chart, and its
actual comparison map is conformal with the specified literal lift. -/
theorem joined_comparison_domain {A B : Curve} {u : ℂ} (hu : u∈H)
    (hA0 : ∃ t : ℝ,A.start=realPt t) (hB0 : ∃ t : ℝ,B.start=realPt t)
    (hA : A.trace⊆closure half\{pole}) (hB : B.trace⊆closure half\{pole})
    {N : Set Sph} (hN : IsOpen N) (hNi : InjOn (coverOut u) N) :
    let V := joinedPhysicalDomain A B u N
    let U := joinedSourceDomain A B u N
    let G := joinedHydroComparison A B u
    IsOpen V ∧ IsOpen U ∧ BijOn (localCoord A.hydroChart) U V ∧
    MapsTo (A.halfCut.g 1) V U ∧ DifferentiableOn ℂ G U ∧ InjOn G U ∧ MapsTo G U H ∧
    EqOn (localCoord (coverOut u ∘ A.hydroChart)) (localCoord B.hydroChart ∘ G) U ∧
    Lift U G (fun z => coverArgument (localCoord A.hydroChart z)+A.hydroArg z-B.hydroArg (G z)) := by
  let V := joinedPhysicalDomain A B u N
  let U := joinedSourceDomain A B u N
  let G := joinedHydroComparison A B u
  let f := localCoord A.hydroChart
  let S := localCoord (coverOut u)
  let g := B.halfCut.g 1
  have hAo : IsOpen (A.halfCut.exterior 1) := by
    obtain ⟨hc,h0,hH⟩ := finite_halfCut_properties hA0 hA
    rw [finite_halfCut_exterior hA0 hA]
    exact (Hydro.isHPHull_fillH_track hc.continuousOn h0.le).isOpen
  have hBo : IsOpen (B.halfCut.exterior 1) := by
    obtain ⟨hc,h0,hH⟩ := finite_halfCut_properties hB0 hB
    rw [finite_halfCut_exterior hB0 hB]
    exact (Hydro.isHPHull_fillH_track hc.continuousOn h0.le).isOpen
  have hAH : A.halfCut.exterior 1⊆H := by rw [finite_halfCut_exterior hA0 hA]; exact diff_subset
  have hBgm : MapsTo g (B.halfCut.exterior 1) H := by
    rw [finite_halfCut_exterior hB0 hB]
    exact (finite_halfCut_mapOut hB0 hB).1.2.mapsTo
  have hBgd : DifferentiableOn ℂ g (B.halfCut.exterior 1) := by
    rw [finite_halfCut_exterior hB0 hB]
    exact (finite_halfCut_mapOut hB0 hB).1.1
  have hBgi : InjOn g (B.halfCut.exterior 1) := by
    rw [finite_halfCut_exterior hB0 hB]
    exact (finite_halfCut_mapOut hB0 hB).1.2.injOn
  have hSd : DifferentiableOn ℂ S H := fun z hz => (differentiableAt_of_deriv_ne_zero ((cover_out_lift hu).2 z hz).1).differentiableWithinAt
  have hSpt (z : ℂ) (hz : z∈H) : pt (S z)=coverOut u (pt z) := by
    obtain ⟨v,hv,he⟩ := cover_out_mem_half hu hz
    exact N4_5.pt_value' (by change coverOut u (pt z)≠pole; rw [←he]; exact OnePoint.coe_ne_infty v)
  have hfc := Hydro.isConformalBijection_localCoord (finite_halfCut_hydro hA0 hA).1.1
  have hfpt (z : ℂ) (hz : z∈H) : pt (f z)=A.hydroChart (pt z) := by
    obtain ⟨v,hv,he⟩ := (finite_halfCut_hydro hA0 hA).1.1.2.2.1.mapsTo (show pt z∈half from ⟨z,hz,rfl⟩)
    exact N4_5.pt_value' (by change A.hydroChart (pt z)≠pole; rw [←he]; exact OnePoint.coe_ne_infty v)
  have hVo : IsOpen V := (hSd.continuousOn.mono (inter_subset_left.trans hAH)).isOpen_inter_preimage
    (hAo.inter (hN.preimage OnePoint.continuous_coe)) hBo
  have hUo : IsOpen U := hfc.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hVo
  have hUH : U⊆H := inter_subset_left
  have hfm : MapsTo f U V := fun z hz => hz.2
  have hSm : MapsTo S V (B.halfCut.exterior 1) := fun z hz => hz.2
  have hSi : InjOn S V := by
    intro z hz w hw he
    apply OnePoint.coe_injective
    apply hNi hz.1.2 hw.1.2
    rw [←hSpt z (hAH hz.1.1),←hSpt w (hAH hw.1.1),he]
  have hInv := finite_hydro_inverse hA0 hA
  have hAgm : MapsTo (A.halfCut.g 1) V U := by
    intro z hz
    have hze : z∈A.halfCut.exterior 1 := hz.1.1
    have hgH : A.halfCut.g 1 z∈H := (finite_halfCut_mapOut hA0 hA).1.2.mapsTo ((finite_halfCut_exterior hA0 hA) ▸ hze)
    exact ⟨hgH,by change localCoord A.hydroChart (A.halfCut.g 1 z)∈V; rw [Hydro.localCoord_pt (hInv.2 z hze)]; exact hz⟩
  have hfb : BijOn f U V := ⟨hfm,hfc.2.injOn.mono hUH,fun z hz =>
    ⟨A.halfCut.g 1 z,hAgm hz,Hydro.localCoord_pt (hInv.2 z hz.1.1)⟩⟩
  have hGd : DifferentiableOn ℂ G U := hBgd.comp (hSd.comp (hfc.1.mono hUH) (fun z hz => hAH (hfm hz).1.1)) (hSm.comp hfm)
  have hGi : InjOn G U := hBgi.comp (hSi.comp hfb.injOn hfm) (hSm.comp hfm)
  have hGm : MapsTo G U H := hBgm.comp (hSm.comp hfm)
  have hGE : EqOn (localCoord (coverOut u ∘ A.hydroChart)) (localCoord B.hydroChart ∘ G) U := by
    intro z hz
    change value (coverOut u (A.hydroChart (pt z)))=value (B.hydroChart (pt (g (S (f z)))))
    rw [←hfpt z (hUH hz), (finite_hydro_inverse hB0 hB).2 _ (hSm (hfm hz)),hSpt (f z) (hAH (hfm hz).1.1)]
  exact ⟨hVo,hUo,hfb,hAgm,hGd,hGi,hGm,hGE,cover_hydro_comparison_lift hu hA0 hB0 hA hB hUo hUH hGd hGm hGE⟩

end IGBlueprint.Lib.N59_2
