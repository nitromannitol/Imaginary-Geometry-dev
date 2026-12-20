import IGBlueprint.Lib.N59_2FiniteHydro
import IGBlueprint.Lib.N59_2FreeRayArgument
import IGBlueprint.RealReadings

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
namespace IGBlueprint.Lib.N59_2
open InteractingSLE

/-- A free physical real point has the actual finite inverse hydro
boundary access given by the boundary value of the map-out function. -/
theorem hydro_free_access {K : Set ℂ} {g : ℂ→ℂ} {f : SphereMap} {cap : NNReal}
    (hK : IsHPHull K) (hg : IsMapOut K g) (hf : Hydro.IsHydro (H\K) cap f)
    {x ρ : ℝ} (hρ : 0<ρ) (hd : Disjoint (ball (x:ℂ) ρ) K) :
    f (realPt (N29_3R.bv g x).re)=realPt x := by
  have hgb := N29_3R.tendsto_bv hK hg hρ hd
  have hreal := N29_3R.im_bv hK hg hρ hd
  have hbev : ∀ᶠ z in 𝓝[H] (x:ℂ), z∈H\K := by
    filter_upwards [(nhdsWithin_le_nhds (ball_mem_nhds (x:ℂ) hρ) :
      ∀ᶠ z in 𝓝[H] (x:ℂ),z∈ball (x:ℂ) ρ), (self_mem_nhdsWithin :
      ∀ᶠ z in 𝓝[H] (x:ℂ),z∈H)] with z hz hzH
    exact ⟨hzH,fun h => disjoint_left.1 hd hz h⟩
  have hval : pt (N29_3R.bv g x)=realPt (N29_3R.bv g x).re := by
    congr 1
    apply Complex.ext <;> simp [realPt,hreal]
  have hpt := N1_1.continuous_pt.tendsto _ |>.comp hgb
  rw [hval] at hpt
  have hev : ∀ᶠ z in 𝓝[H] (x:ℂ), pt (g z)∈closure half :=
    hbev.mono (fun z hz => subset_closure ⟨_,hg.1.2.mapsTo hz,rfl⟩)
  have hlim := tendsto_nhdsWithin_iff.2 ⟨hpt,hev⟩
  have hp : realPt (N29_3R.bv g x).re∈closure half := N2_9.realPt_mem_closure_half _
  have hlimf := (hf.1.2 _ hp).tendsto.comp hlim
  have hF := (Hydro.isConformalBijection_localCoord hf.1.1).2
  have heq : ∀ᶠ z in 𝓝[H] (x:ℂ), f (pt (g z))=pt z := by
    filter_upwards [hbev] with z hz
    obtain ⟨w,hw,he⟩ := hF.surjOn hz
    have hi := (Hydro.isHydro_unique hK rfl hf).2 _ hg w hw
    rw [←he,hi]
    obtain ⟨y,hy,he'⟩ := hf.1.1.2.2.1.mapsTo (show pt w∈half from ⟨w,hw,rfl⟩)
    rw [←he',Hydro.localCoord_pt he'.symm]
  have hlimx : Tendsto pt (𝓝[H] (x:ℂ)) (𝓝 (realPt x)) :=
    (N1_1.continuous_pt.tendsto _).mono_left nhdsWithin_le_nhds
  letI : (𝓝[H] (x:ℂ)).NeBot := N29_3R.neBot x
  exact tendsto_nhds_unique (hlimf.congr' heq) hlimx

/-- Free real access is unique in the continuous compactification of
the mapping-out inverse. -/
theorem hydro_free_access_unique {K : Set ℂ} {g : ℂ→ℂ} {f : SphereMap} {cap : NNReal}
    (hK : IsHPHull K) (hg : IsMapOut K g) (hf : Hydro.IsHydro (H\K) cap f)
    {x ρ : ℝ} (hρ : 0<ρ) (hd : Disjoint (ball (x:ℂ) ρ) K)
    {z : Sph} (hz : z∈closure half) (he : f z=realPt x) :
    z=realPt (N29_3R.bv g x).re := by
  letI : (𝓝[half] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have hfc : Tendsto f (𝓝[half] z) (𝓝 (realPt x)) := by
    rw [←he]
    exact ((hf.1.2 z hz).mono subset_closure).tendsto
  have hval := (N4_5.continuousAt_value (p:=realPt x) (by simp [realPt,pt,pole])).tendsto.comp hfc
  have hval' : Tendsto (value ∘ f) (𝓝[half] z) (𝓝 (x:ℂ)) := hval
  have hH : ∀ᶠ w in 𝓝[half] z,value (f w)∈H := by
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ w in 𝓝[half] z,w∈half)] with w hw
    obtain ⟨v,hv,heq⟩ := hf.1.1.2.2.1.mapsTo hw
    rw [←heq]
    exact hv.1
  have hvalH := tendsto_nhdsWithin_iff.2 ⟨hval',hH⟩
  have hlim := (N29_3R.tendsto_bv hK hg hρ hd).comp hvalH
  have hpt := N1_1.continuous_pt.tendsto _ |>.comp hlim
  have hreal := N29_3R.im_bv hK hg hρ hd
  have hEq : pt (N29_3R.bv g x)=realPt (N29_3R.bv g x).re := by
    congr 1
    apply Complex.ext <;> simp [realPt,hreal]
  rw [hEq] at hpt
  have hId : (pt ∘ g ∘ value ∘ f) =ᶠ[𝓝[half] z] id := by
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ w in 𝓝[half] z,w∈half)] with w hw
    obtain ⟨v,hv,rfl⟩ := hw
    change pt (g (localCoord f v))=pt v
    rw [(Hydro.isHydro_unique hK rfl hf).2 _ hg v hv]
  exact (tendsto_nhds_unique (hpt.congr' hId) (tendsto_id.mono_left nhdsWithin_le_nhds)).symm

end IGBlueprint.Lib.N59_2
