import IGBlueprint.Lib.N25_6TubeRelativeNeighborhood
import IGBlueprint.Lib.N2_3Phys
import IGBlueprint.Lib.N30_2Trace

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper N21_3
open SupercriticalConformalCovariance

/-- A Jordan chart in the reciprocal disk composes with the old
exterior map and physical seed translation. The interior chart
is conformal even if the two old slit flanks have the same physical
image on the closed boundary. -/
theorem reciprocal_chordChart {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {V : Set ℂ}
    (hV : IsOpen V) (hVD : V⊆puncDisc)
    {G : SphereMap} (hGc : ContinuousOn G (closure half))
    (hGcl : G '' closure half=pt '' closure V)
    (hG : IsConformalBijection (localCoord G) H V)
    {z : ℂ} (hZ : ∀ u∈V,chart (e.inv s) u+z∈H) :
    let F := translate z∘e.inv s∘G
    let A := F '' half
    ChordChart F A (F (pt 0)) (F pole)∧A⊆half\(translate z '' (pt '' e.trace s))∧
      (∀ w∈H,localCoord F w=chart (e.inv s) (localCoord G w)+z) := by
  intro F A
  have hVcl : pt '' closure V⊆closure disc := by
    have hc : ContinuousOn pt (closure V):=OnePoint.continuous_coe.continuousOn
    exact hc.image_closure.trans (closure_mono (image_mono (hVD.trans (fun z hz=>hz.1))))
  have hGmap : MapsTo G (closure half) (closure disc) := fun q hq=>
    hVcl (hGcl ▸ mem_image_of_mem G hq)
  have hGfin : ∀ q∈closure half, G q≠pole := by
    intro q hq he
    obtain ⟨u,_,hu⟩:=hGcl ▸ mem_image_of_mem G hq
    exact pt_ne_pole u (hu.trans he)
  have hGcoord : ∀ w∈H,pt (localCoord G w)=G (pt w) := fun w hw=>
    N4_5.pt_value' (hGfin _ (subset_closure (N1_1.pt_mem_half_iff.2 hw)))
  let f := fun w=>chart (e.inv s) (localCoord G w)+z
  have hchart := isConformalBijection_chart hf
  have hfd : DifferentiableOn ℂ f H := (hchart.1.comp hG.1
    (hG.2.mapsTo.mono_right hVD)).add_const z
  have hfi : InjOn f H := by
    intro u hu v hv he
    exact hG.2.injOn hu hv (hchart.2.injOn (hVD (hG.2.mapsTo hu))
      (hVD (hG.2.mapsTo hv)) (add_right_cancel he))
  have hFpt : ∀ w∈H,F (pt w)=pt (f w) := by
    intro w hw
    change translate z (e.inv s (G (pt w)))=_
    rw [←hGcoord w hw,chart_spec hf (hVD (hG.2.mapsTo hw))]
    rfl
  have hFcoord : EqOn (localCoord F) f H := by
    intro w hw;change value (F (pt w))=f w;rw [hFpt w hw];rfl
  have hAeq : A=pt '' (f '' H) := by
    change F '' (pt '' H)=_
    rw [image_image,image_image]
    exact (show EqOn (F∘pt) (pt∘f) H from hFpt).image_eq
  have hAo : IsOpen A := by
    rw [hAeq]
    exact OnePoint.isOpenMap_coe _ (SmallGammaGeodesics.CC.isOpen_image_conf isOpen_H hfd hfi)
  have hAc : IsConnected A := by
    rw [hAeq]
    exact ((convex_H.isConnected ⟨I,show 0<I.im by simp⟩).image _ hfd.continuousOn).image _
      OnePoint.continuous_coe.continuousOn
  have hFc : ContinuousOn F (closure half) :=
    (N30_2Trace.continuous_translate z).comp_continuousOn (hf.1.2.comp hGc hGmap)
  have hFbij : BijOn F half A := by
    refine ⟨mapsTo_image _ _,?_,surjOn_image _ _⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    rw [hFpt u hu,hFpt v hv] at he
    exact congrArg pt (hfi hu hv (pt_injective he))
  refine ⟨⟨⟨⟨N1_2.isRegion_half,⟨hAo,hAc⟩,hFbij,hFc.mono subset_closure,?_⟩,hFc⟩,
    rfl,rfl⟩,?_,hFcoord⟩
  · intro w hw _
    have hH := N1_1.pt_mem_half_iff.1 hw
    exact (hfd.congr hFcoord).differentiableAt (isOpen_H.mem_nhds hH)
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨w,hw,rfl⟩:=hq
    rw [hFpt w hw]
    refine ⟨N1_1.pt_mem_half_iff.2 (hZ _ (hG.2.mapsTo hw)),?_⟩
    rintro ⟨_,⟨u,hu,rfl⟩,he⟩
    have ht : chart (e.inv s) (localCoord G w)=u := by
      have h:=pt_injective he
      exact (add_right_cancel h).symm
    have hmem:=hchart.2.mapsTo (hVD (hG.2.mapsTo hw))
    have hnot:=unboundedComp_subset (e.trace s) hmem
    exact hnot ⟨u,hu,congrArg pt ht.symm⟩

end IGBlueprint.Lib.N25_6
