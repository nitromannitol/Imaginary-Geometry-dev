import IGBlueprint.Lib.N59_2HydroBoundaryLift
import IGBlueprint.Lib.N59_2FreshApproach
import IGBlueprint.Lib.N4_6PositiveReal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
open ComplexConjugate
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- Actual finite hydro charts at a common fresh slit tip have a real
holomorphic comparison collar when the local traces and exterior
components agree under the physical chart. -/
theorem local_hydro_comparison {A B : Curve} {P : SphereMap}
    (h0A : ∃ t : ℝ,A.start=realPt t) (h0B : ∃ t : ℝ,B.start=realPt t)
    (ha : A.freshChart A.driver) (hb : B.freshChart B.driver)
    (hPtip : P A.finish=B.finish)
    {V : Set ℂ} (hV : IsOpen V) (hpV : value A.finish∈V) (hVH : V⊆H)
    (hP : DifferentiableOn ℂ (localCoord P) V) (hPi : InjOn (localCoord P) V)
    (hPfinite : ∀ z∈V,P (pt z)≠pole) (hPH : MapsTo (localCoord P) V H)
    (htrace : MapsTo (localCoord P) (V∩A.halfCut.track 1) (B.halfCut.track 1))
    (hAex : V\A.halfCut.track 1⊆A.halfCut.exterior 1)
    (hBex : MapsTo (localCoord P) (V\A.halfCut.track 1) (B.halfCut.exterior 1)) :
    ∃ G : ℂ→ℂ,∃ ε>0,
      G A.driver=(B.driver:ℂ) ∧ DifferentiableOn ℂ G (ball (A.driver:ℂ) ε) ∧
      (∀ z∈ball (A.driver:ℂ) ε,G (conj z)=conj (G z)) ∧
      MapsTo G (ball (A.driver:ℂ) ε∩H) H ∧ InjOn G (ball (A.driver:ℂ) ε∩H) ∧
      EqOn (localCoord (P ∘ A.hydroChart)) (localCoord B.hydroChart ∘ G) (ball (A.driver:ℂ) ε∩H) ∧
      (∃ d : ℝ,0<d ∧ deriv G A.driver=(d:ℂ)) := by
  let f := localCoord A.hydroChart
  let x := A.driver
  let y := B.driver
  let S := localCoord P
  have hfinA : A.finish≠pole := by obtain ⟨z,hz,he⟩ := ha.1.2.1; rw [←he]; exact OnePoint.coe_ne_infty z
  have hfinB : B.finish≠pole := by obtain ⟨z,hz,he⟩ := hb.1.2.1; rw [←he]; exact OnePoint.coe_ne_infty z
  have hfC : ContinuousOn (A.hydroChart ∘ pt) Hbar := ha.2.1.1.2.comp OnePoint.continuous_coe.continuousOn
    (fun z hz => N4_5.pt_mem_closure_half hz)
  have hxH : (x:ℂ)∈Hbar := by simp [Hbar]
  have hxV : (A.hydroChart ∘ pt) x∈pt '' V := by
    change A.hydroChart (realPt x)∈pt '' V
    rw [ha.2.2.1]
    exact ⟨value A.finish,hpV,N4_5.pt_value' hfinA⟩
  have hnear := (hfC (x:ℂ) hxH).preimage_mem_nhdsWithin ((OnePoint.isOpen_image_coe.2 hV).mem_nhds hxV)
  obtain ⟨ε,hε,hεV⟩ := Metric.nhdsWithin_basis_ball.mem_iff.1 hnear
  let W := Hbar∩ball (x:ℂ) ε
  let U := H∩ball (x:ℂ) ε
  have hUW : U⊆W := fun z hz => ⟨(show 0<z.im from hz.1).le,hz.2⟩
  have hfm (z : ℂ) (hz : z∈W) : A.hydroChart (pt z)=pt (f z) ∧ f z∈V := by
    obtain ⟨w,hw,he⟩ := hεV ⟨hz.2,hz.1⟩
    have he' : f z=w := by exact Hydro.localCoord_pt he.symm
    rw [he']
    exact ⟨he.symm,hw⟩
  have hfc : ContinuousOn f W := fun z hz => (N4_5.continuousAt_value (by change A.hydroChart (pt z)≠pole; rw [(hfm z hz).1]; exact OnePoint.coe_ne_infty _)).comp_continuousWithinAt (f := A.hydroChart ∘ pt) ((hfC z hz.1).mono inter_subset_left)
  have hfm' : MapsTo f W V := fun z hz => (hfm z hz).2
  let Q : ℂ→Sph := pt ∘ S ∘ f
  have hQc : ContinuousOn Q W := OnePoint.continuous_coe.continuousOn.comp (hP.continuousOn.comp hfc hfm') (mapsTo_univ _ _)
  have hAF := Hydro.isConformalBijection_localCoord ha.2.1.1.1
  have hQmap : MapsTo Q U (pt '' B.halfCut.exterior 1) := by
    intro z hz
    have hfe := hAF.2.mapsTo hz.1
    have hfn : f z∉A.halfCut.track 1 := by
      rw [finite_halfCut_exterior h0A ha.1.1] at hfe
      exact fun h => hfe.2 ⟨hfe.1,Or.inl (subset_closure h)⟩
    exact ⟨S (f z),hBex ⟨hfm' (hUW hz),hfn⟩,rfl⟩
  have hQfin (z : ℂ) (hz : z∈W) : Q z≠pole := OnePoint.coe_ne_infty _
  have hQbound (z : ℂ) (hz : z∈ball (x:ℂ) ε) (hz0 : z.im=0) : Q z∉pt '' B.halfCut.exterior 1 := by
    have hzW : z∈W := ⟨hz0.ge,hz⟩
    have hfV := hfm' hzW
    have hfA : f z∈A.halfCut.track 1 := by
      by_contra h
      have hfe := hAex ⟨hfV,h⟩
      have hzr : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hz0]
      have h : A.hydroChart (pt z)∉pt '' A.halfCut.exterior 1 := by
        rw [hzr]
        exact finite_hydro_real_not_exterior h0A ha.1.1 z.re
      exact h ⟨f z,hfe,(hfm z hzW).1.symm⟩
    rintro ⟨w,hw,he⟩
    have hw' : w=S (f z) := OnePoint.coe_injective he
    rw [hw',finite_halfCut_exterior h0B hb.1.1] at hw
    exact hw.2 ⟨hw.1,Or.inl (subset_closure (htrace ⟨hfV,hfA⟩))⟩
  let g : Sph→Sph := pt ∘ B.halfCut.g 1 ∘ value
  have hbg := finite_halfCut_mapOut h0B hb.1.1
  have hgC : ContinuousOn (B.halfCut.g 1) (B.halfCut.exterior 1) := by rw [finite_halfCut_exterior h0B hb.1.1]; exact hbg.1.1.continuousOn
  have hgval : MapsTo value (pt '' B.halfCut.exterior 1) (B.halfCut.exterior 1) := by rintro _ ⟨z,hz,rfl⟩; exact hz
  have hgC' : ContinuousOn g (pt '' B.halfCut.exterior 1) := OnePoint.continuous_coe.continuousOn.comp
    (hgC.comp (fun p hp => by obtain ⟨z,hz,rfl⟩ := hp; exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty z)).continuousWithinAt) hgval) (mapsTo_univ _ _)
  have hgm : MapsTo g (pt '' B.halfCut.exterior 1) half := by
    rintro _ ⟨z,hz,rfl⟩
    rw [finite_halfCut_exterior h0B hb.1.1] at hz
    exact ⟨_,hbg.1.2.mapsTo hz,rfl⟩
  have hgInv (z : Sph) (hz : z∈pt '' B.halfCut.exterior 1) : B.hydroChart (g z)=z := by
    obtain ⟨w,hw,rfl⟩ := hz
    exact (finite_hydro_inverse h0B hb.1.1).2 w hw
  obtain ⟨J,hJc,hJE,hJf,hJr⟩ := hydro_boundary_lift hb.2.1.1 hb.2.1.2.1 hgC' hgm hgInv hQc hQmap hQfin hQbound
  have hJval (z : ℂ) (hz : z∈U) : J z=B.halfCut.g 1 (S (f z)) := hJE hz
  have hJm : MapsTo J U H := by
    intro z hz
    rw [hJval z hz]
    have h := hQmap hz
    obtain ⟨w,hw,he⟩ := h
    have hw' : w=S (f z) := OnePoint.coe_injective he
    rw [hw',finite_halfCut_exterior h0B hb.1.1] at hw
    exact hbg.1.2.mapsTo hw
  have hgD : DifferentiableOn ℂ (B.halfCut.g 1) (B.halfCut.exterior 1) := by rw [finite_halfCut_exterior h0B hb.1.1]; exact hbg.1.1
  have hSfm : MapsTo (S ∘ f) U (B.halfCut.exterior 1) := by
    intro z hz
    obtain ⟨w,hw,he⟩ := hQmap hz
    exact (OnePoint.coe_injective he) ▸ hw
  have hJd : DifferentiableOn ℂ J U := (hgD.comp (hP.comp (hAF.1.mono inter_subset_left) (hfm'.mono_left hUW)) hSfm).congr (fun z hz => hJval z hz)
  have hJinj : InjOn J U := by
    intro z hz w hw h
    have he : Q z=Q w := by rw [←hJf z (hUW hz),←hJf w (hUW hw),h]
    exact hAF.2.injOn hz.1 hw.1 (hPi (hfm' (hUW hz)) (hfm' (hUW hw)) (OnePoint.coe_injective he))
  obtain ⟨G,hGd,hGE,hGsym⟩ := CA.exists_reflection_extension hJd hJc hJr
  have hGm : MapsTo G (ball (x:ℂ) ε∩H) H := by intro z hz; rw [hGE ⟨(show 0<z.im from hz.2).le,hz.1⟩]; exact hJm ⟨hz.2,hz.1⟩
  have hGi : InjOn G (ball (x:ℂ) ε∩H) := by
    intro z hz w hw he
    rw [hGE ⟨(show 0<z.im from hz.2).le,hz.1⟩,hGE ⟨(show 0<w.im from hw.2).le,hw.1⟩] at he
    exact hJinj ⟨hz.2,hz.1⟩ ⟨hw.2,hw.1⟩ he
  have hxW : (x:ℂ)∈W := ⟨hxH,mem_ball_self hε⟩
  have hJx : J x=(y:ℂ) := by
    have hJreal : (J x).im=0 := hJr _ (mem_ball_self hε) (by simp)
    have hJr' : (J x).re= y := hb.2.2.2 _ (by
      have h := hJf _ hxW
      have hJco : ((J x).re:ℂ)=J x := by apply Complex.ext <;> simp [hJreal]
      change B.hydroChart (pt ((J x).re:ℂ))=B.finish
      rw [hJco,h]
      change pt (value (P (pt (f x))))=B.finish
      rw [←(hfm x hxW).1,show A.hydroChart (pt x)=A.finish from ha.2.2.1,hPtip,N4_5.pt_value' hfinB])
    apply Complex.ext <;> simp [hJr',hJreal]
  refine ⟨G,ε,hε,?_,hGd,hGsym,hGm,hGi,?_,N4_6PositiveReal.reflected_deriv_positive hε hGd (fun z hz hz0 => by rw [hGE ⟨hz0.ge,hz⟩]; exact hJr z hz hz0) hGm hGi⟩
  · rw [hGE hxW,hJx]
  · intro z hz
    have hzW : z∈W := ⟨(show 0<z.im from hz.2).le,hz.1⟩
    change value (P (A.hydroChart (pt z)))=value (B.hydroChart (pt (G z)))
    rw [hGE hzW]
    rw [(hfm z hzW).1,hJf z hzW]
    rfl

end IGBlueprint.Lib.N59_2
