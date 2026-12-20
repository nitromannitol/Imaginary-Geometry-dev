import IGBlueprint.Lib.N59_2FreshApproach
import IGBlueprint.Lib.N4_6PositiveReal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
open ComplexConjugate
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- At a free finite real physical point, the inverse hydro chart has
its actual reflected regular boundary collar. -/
theorem free_inverse_hydro_collar {A : Curve} (h0 : ∃ t : ℝ,A.start=realPt t)
    (ha : A.trace⊆closure half\{pole}) {x r ρ : ℝ} (hρ : 0<ρ)
    (hfree : Disjoint (ball (r:ℂ) ρ) (fillH (A.halfCut.track 1)))
    (hx : A.hydroChart (realPt x)=realPt r) :
    ∃ ε>0,∃ F : ℂ→ℂ,DifferentiableOn ℂ F (ball (x:ℂ) ε) ∧
      EqOn F (localCoord A.hydroChart) (Hbar∩ball (x:ℂ) ε) ∧
      F x=(r:ℂ) ∧ (∀ z∈ball (x:ℂ) ε,F (conj z)=conj (F z)) ∧
      MapsTo F (ball (x:ℂ) ε∩H) H ∧ InjOn F (ball (x:ℂ) ε∩H) ∧
      ∃ d : ℝ,0<d ∧ deriv F x=(d:ℂ) := by
  let f := A.hydroChart
  let j := localCoord f
  have hf := finite_halfCut_hydro h0 ha
  have hc : ContinuousOn (f ∘ pt) Hbar := hf.1.2.comp OnePoint.continuous_coe.continuousOn
    (fun z hz => N4_5.pt_mem_closure_half hz)
  have hxH : (x:ℂ)∈Hbar := by simp [Hbar]
  have hxball : (f ∘ pt) (x:ℂ)∈pt '' ball (r:ℂ) ρ := by
    change A.hydroChart (realPt x)∈_
    rw [hx]
    exact ⟨r,mem_ball_self hρ,rfl⟩
  have hnear := (hc (x:ℂ) hxH).preimage_mem_nhdsWithin ((OnePoint.isOpen_image_coe.2 isOpen_ball).mem_nhds hxball)
  obtain ⟨ε,hε,hεball⟩ := Metric.nhdsWithin_basis_ball.mem_iff.1 hnear
  let W := Hbar∩ball (x:ℂ) ε
  have hjfinite (z : ℂ) (hz : z∈W) : f (pt z)=pt (j z) ∧ j z∈ball (r:ℂ) ρ := by
    obtain ⟨w,hw,he⟩ := hεball ⟨hz.2,hz.1⟩
    have hj := Hydro.localCoord_pt he.symm
    change f (pt z)=pt (localCoord f z) ∧ localCoord f z∈_
    rw [hj]
    exact ⟨he.symm,hw⟩
  have hjc : ContinuousOn j W := by
    intro z hz
    have hfin : f (pt z)≠pole := by rw [(hjfinite z hz).1]; exact OnePoint.coe_ne_infty _
    exact (show ContinuousWithinAt (value ∘ (f ∘ pt)) W z from
      (N4_5.continuousAt_value hfin).comp_continuousWithinAt (f := f ∘ pt) ((hc z hz.1).mono inter_subset_left))
  have hfc := Hydro.isConformalBijection_localCoord hf.1.1
  have hfcl : MapsTo f (closure half) (closure half) := by
    have hm : MapsTo f half half := by
      intro p hp
      obtain ⟨v,hv,he⟩ := hf.1.1.2.2.1.mapsTo hp
      change A.hydroChart p∈half
      rw [←he]
      exact ⟨v,by rw [finite_halfCut_exterior h0 ha] at hv; exact hv.1,rfl⟩
    exact hm.closure_of_continuousOn hf.1.2
  have hjr (z : ℂ) (hz : z∈ball (x:ℂ) ε) (hz0 : z.im=0) : (j z).im=0 := by
    have hzW : z∈W := ⟨hz0.ge,hz⟩
    have hJ : pt (j z)∈closure half := (hjfinite z hzW).1 ▸ hfcl (N4_5.pt_mem_closure_half hz0.ge)
    have hjnonneg := N1_1.mem_closure_half hJ
    by_contra! hn
    have hjH : j z∈H := lt_of_le_of_ne hjnonneg (Ne.symm hn)
    have hjE : j z∈A.halfCut.exterior 1 := by
      rw [finite_halfCut_exterior h0 ha]
      exact ⟨hjH,fun h => disjoint_left.1 hfree (hjfinite z hzW).2 h⟩
    have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hz0]
    apply finite_hydro_real_not_exterior h0 ha z.re
    exact ⟨j z,hjE,by rw [←(hjfinite z hzW).1,he]; rfl⟩
  obtain ⟨F,hFd,hFE,hFr⟩ := CA.exists_reflection_extension (hfc.1.mono inter_subset_left) hjc hjr
  have hFm : MapsTo F (ball (x:ℂ) ε∩H) H := by
    intro z hz
    rw [hFE ⟨(show 0<z.im from hz.2).le,hz.1⟩]
    have h := hfc.2.mapsTo hz.2
    rw [finite_halfCut_exterior h0 ha] at h
    exact h.1
  have hFi : InjOn F (ball (x:ℂ) ε∩H) := by
    intro z hz w hw he
    rw [hFE ⟨(show 0<z.im from hz.2).le,hz.1⟩,hFE ⟨(show 0<w.im from hw.2).le,hw.1⟩] at he
    exact hfc.2.injOn hz.2 hw.2 he
  have hFx : F x=(r:ℂ) := by rw [hFE ⟨hxH,mem_ball_self hε⟩]; exact Hydro.localCoord_pt hx
  obtain ⟨d,hd,hder⟩ := N4_6PositiveReal.reflected_deriv_positive hε hFd
    (fun z hz hz0 => (hFE ⟨hz0.ge,hz⟩).symm ▸ hjr z hz hz0) hFm hFi
  exact ⟨ε,hε,F,hFd,hFE,hFx,hFr,hFm,hFi,d,hd,hder⟩

end IGBlueprint.Lib.N59_2
