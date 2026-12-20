import IGBlueprint.Lib.N59_2HydroFreeAccess
import IGBlueprint.Lib.N59_2FreeRayOrder
import IGBlueprint.Lib.N59_2HydroLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N59_2
open InteractingSLE

/-- Every finite history has an untouched positive real ray beyond its
hull. The actual inverse hydro access there is beyond any prescribed
real bound, with literal inverse-argument limit zero. -/
theorem finite_far_access {A : Curve} (h0 : ∃ x : ℝ,A.start=realPt x)
    (ha : A.trace⊆closure half\{pole}) (M : ℝ) :
    ∃ R>0,∀ r∈Ici R,∃ x : ℝ,M<x ∧ A.hydroChart (realPt x)=realPt r ∧
      Tendsto A.hydroArg (𝓝[H] (x:ℂ)) (𝓝 0) ∧
      ∃ ρ>0,Disjoint (ball (r:ℂ) ρ) (fillH (A.halfCut.track 1)) := by
  let K := fillH (A.halfCut.track 1)
  let g := A.halfCut.g 1
  obtain ⟨hc,hc0,hch⟩ := finite_halfCut_properties h0 ha
  have hK : IsHPHull K := Hydro.isHPHull_fillH_track hc.continuousOn hc0.le
  have hE := finite_halfCut_exterior h0 ha
  have hg := finite_halfCut_mapOut h0 ha
  have hf := finite_halfCut_hydro h0 ha
  have hf' : Hydro.IsHydro (H\K) (A.halfCut.cap 1) A.hydroChart := by
    change Hydro.IsHydro (A.halfCut.exterior 1) (A.halfCut.cap 1) A.hydroChart at hf
    rwa [hE] at hf
  obtain ⟨T,hT⟩ := hK.2.1.subset_ball (0:ℂ)
  obtain ⟨B,hB⟩ := N29_3R.abs_bv_sub_le hK hg
  let R := max (max (T+2) 1) (M+|B|+1)
  have hR : 0<R := zero_lt_one.trans_le ((le_max_right (T+2) 1).trans (le_max_left _ _))
  have hfree (r : ℝ) (hr : r∈Ici R) : ∃ ρ>0,Disjoint (ball (r:ℂ) ρ) K := by
    refine ⟨1,zero_lt_one,disjoint_left.2 ?_⟩
    intro z hz hk
    have hrT : T+2≤r := (le_max_left (T+2) 1).trans ((le_max_left _ _).trans hr)
    have hrpos : 0<r := hR.trans_le hr
    have hb := hT hk
    rw [mem_ball,dist_zero_right] at hb
    rw [mem_ball,dist_eq_norm] at hz
    have hh := norm_sub_norm_le (r:ℂ) z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hrpos,norm_sub_rev] at hh
    linarith
  obtain ⟨hα,hlim⟩ := finite_halfCut_arg h0 ha
  rw [hE] at hα hlim
  have harg := free_ray_argument_zero hK hg hα hlim (J:=Ici R) isPreconnected_Ici hfree
    (fun D => ⟨max R (|D|+1),by change R ≤ max R (|D|+1); exact le_max_left R (|D|+1),by
      have h := le_max_right R (|D|+1)
      rw [abs_of_pos (hR.trans_le (le_max_left _ _))]
      linarith [le_abs_self D]⟩)
  refine ⟨R,hR,fun r hr => ?_⟩
  obtain ⟨ρ,hρ,hρK⟩ := hfree r hr
  let x := (N29_3R.bv g r).re
  have hxr : M<x := by
    have hh := (abs_le.1 (hB r ⟨ρ,hρ,hρK⟩)).1
    dsimp [x]
    linarith [(le_max_right (max (T+2) 1) (M+|B|+1)).trans hr,le_abs_self B]
  have he := hydro_free_access hK hg hf' hρ hρK
  refine ⟨x,hxr,he,?_,ρ,hρ,hρK⟩
  have hmem : ∀ᶠ z in 𝓝[H] (x:ℂ),z∈H := self_mem_nhdsWithin
  have hpt : Tendsto pt (𝓝[H] (x:ℂ)) (𝓝[closure half] (realPt x)) :=
    tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      hmem.mono (fun z hz => subset_closure ⟨z,hz,rfl⟩)⟩
  have hfc := (hf.1.2 _ (N4_5B.realPt_mem_frontier x).1).tendsto.comp hpt
  rw [he] at hfc
  have hval := (N4_5.continuousAt_value (p:=realPt r) (by simp [realPt,pt,pole])).tendsto.comp hfc
  have hfH : Tendsto (localCoord A.hydroChart) (𝓝[H] (x:ℂ)) (𝓝[H] (r:ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hval,hmem.mono (fun z hz => (Hydro.isConformalBijection_localCoord hf.1.1).2.mapsTo hz |>.1)⟩
  have hh := ((harg r hr).comp hfH).neg
  change Tendsto (fun z => -A.halfCut.argDeriv 1 (localCoord A.hydroChart z)) (𝓝[H] (x:ℂ)) (𝓝 0)
  simpa only [neg_zero,Function.comp_apply] using hh

end IGBlueprint.Lib.N59_2
