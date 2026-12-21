import IGBlueprint.Lib.N4_1LaunchFilledCap
import InteractingSLE.Spec.Sec7.R5LfReflect
import IGBlueprint.Lib.N4_1Cut

/-! The open mapping theorem in the interior and Schwarz reflection
on a real contact give relative half-plane neighborhoods in the
image of a compact buffered chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem relative_image_halfball {K : Set ℂ} {f : ℂ → ℂ} (hc : ContinuousOn f K)
    (hi : InjOn f K) (hH : MapsTo f (K∩H) H)
    (hR : ∀ z∈K, z.im=0 → (f z).im=0)
    {x : ℂ} (hx : x∈Hbar) {r : ℝ} (hr : 0<r)
    (hK : ball x r ∩ Hbar⊆K) (hd : DifferentiableOn ℂ f (ball x r ∩ H)) :
    ∃ ε>0, ball (f x) ε ∩ H⊆f '' K := by
  have hx' : 0≤x.im := hx
  rcases hx'.eq_or_lt with he|he
  · have hxreal : x=((x.re:ℝ):ℂ) := Complex.ext rfl (by simpa using he.symm)
    rw [hxreal] at hK hd ⊢
    let U := ball (x.re:ℂ) r
    have hsub : H∩U⊆K := fun z hz => hK ⟨hz.2,QuantumZipper.H_subset_Hbar hz.1⟩
    obtain ⟨ε,hε,hball⟩ := Sec7.R5Lift.exists_halfBall_subset_image_of_reflect hr
      (hd.mono (by intro z hz; exact ⟨hz.2,hz.1⟩))
      (hc.mono (by intro z hz; exact hK ⟨hz.2,hz.1⟩))
      (fun z hz h => hR z (hK ⟨hz,show 0≤z.im by rw [h]⟩) h)
      (fun z hz => hH ⟨hsub hz,hz.1⟩) (hi.mono hsub)
    exact ⟨ε,hε,fun z hz => image_mono hsub (hball ⟨hz.2,hz.1⟩)⟩
  · have hB : IsOpen (ball x r∩H) := isOpen_ball.inter isOpen_H
    have hsub : ball x r∩H⊆K := fun z hz => hK ⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩
    have ho := QuantumZipper.CA.isOpen_image_of_injOn' hB hd (hi.mono hsub)
    have hmem : f x∈f '' (ball x r∩H) := ⟨x,⟨mem_ball_self hr,he⟩,rfl⟩
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 ho _ hmem
    exact ⟨ε,hε,fun z hz => image_mono hsub (hball hz.1)⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.relative_image_halfball

/-! The common image cap is a compact relative neighborhood away
from its physical edge. A reference path stopped at this edge
therefore remains in the exact protected closed cap. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

def launchClosedCap (N : Nest) (A : Launch) : Set ℂ :=
  localCoord A.embed '' closure (points N.inner.inside)

def launchCapEdge (N : Nest) (A : Launch) : Set ℂ :=
  value '' (A.embed '' N.inner.edge.trace)

theorem launchClosedCap_pt {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    pt '' launchClosedCap N A=A.embed '' closure (onSphere N.inner.inside) := by
  ext p
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨pt z,map_mem_closure (f := pt) OnePoint.continuous_coe hz (mapsTo_image _ _),
      (launch_inner_pt_closure hN hA hz).symm⟩
  · rintro ⟨z,hz,rfl⟩
    have hn : z≠pole := fun he => hN.1.2.2.2.2.2.2.2 (he ▸ hz)
    rcases z with _ | w
    · exact (hn rfl).elim
    · change pt w∈closure (onSphere N.inner.inside) at hz
      change A.embed (pt w)∈pt '' launchClosedCap N A
      have hw : w∈closure (points N.inner.inside) := by
        rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
        exact hz
      exact ⟨localCoord A.embed w,⟨w,hw,rfl⟩,launch_inner_pt_closure hN hA hw⟩

theorem launchCapEdge_subset {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    launchCapEdge N A⊆launchClosedCap N A := by
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  have hpcl : p∈closure (onSphere N.inner.inside) :=
    frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hp)
  have he := embed_eq_pt_value hA (closure_inner_subset hN hpcl)
  have hm : pt (value (A.embed p))∈pt '' launchClosedCap N A := by
    rw [launchClosedCap_pt hN hA,←he]
    exact ⟨p,hpcl,rfl⟩
  exact OnePoint.coe_injective.mem_set_image.1 hm

theorem launchCapEdge_pt {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    pt '' launchCapEdge N A=A.embed '' N.inner.edge.trace := by
  rw [launchCapEdge,image_image]
  have he : EqOn (fun z => pt (value z)) id (A.embed '' N.inner.edge.trace) := by
    rintro _ ⟨p,hp,rfl⟩
    have hpcl : p∈closure (onSphere N.inner.inside) :=
      frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hp)
    exact (embed_eq_pt_value hA (closure_inner_subset hN hpcl)).symm
  rw [he.image_eq,image_id]

theorem isCompact_launchCapEdge {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    IsCompact (launchCapEdge N A) := by
  have hpcl : N.inner.edge.trace⊆closure (onSphere N.inner.inside) :=
    fun p hp => frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hp)
  have hK := (isCompact_trace N.inner.edge).image_of_continuousOn (hA.2.2.1.mono (hpcl.trans (closure_inner_subset hN)))
  refine hK.image_of_continuousOn ?_
  intro z hz
  have he : z≠pole := by
    obtain ⟨p,hp,rfl⟩ := hz
    exact fun h => hA.2.2.2.2.2.1 ⟨p,closure_inner_subset hN (hpcl hp),h⟩
  rcases z with _ | w
  · exact (he rfl).elim
  · exact (N1_1.continuousAt_value w).continuousWithinAt

theorem launch_cap_local_ball {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {z : ℂ} (hz : z∈launchClosedCap N A) (he : z∉launchCapEdge N A) :
    ∃ δ>0, ball z δ∩Hbar⊆launchClosedCap N A := by
  have hz' : pt z∈A.embed '' closure (onSphere N.inner.inside) := by
    rw [← launchClosedCap_pt hN hA]
    exact ⟨z,hz,rfl⟩
  have he' : pt z∉A.embed '' N.inner.edge.trace := by
    rw [← launchCapEdge_pt hN hA]
    exact fun h => he (OnePoint.coe_injective.mem_set_image.1 h)
  obtain ⟨V,hV,hzV,hsub⟩ := hloc_launch hN hA _ hz' he'
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 (hV.preimage OnePoint.continuous_coe) z hzV
  refine ⟨δ,hδ,fun w hw => OnePoint.coe_injective.mem_set_image.1 ?_⟩
  change pt w∈pt '' launchClosedCap N A
  rw [launchClosedCap_pt hN hA]
  exact hsub ⟨hball hw.1,pt_mem_closure_half hw.2⟩

theorem image_cap_local_ball {C J : Set ℂ} (hC : IsCompact C) (hCH : C⊆Hbar)
    (hJ : J⊆C) {f : ℂ → ℂ} (hfc : ContinuousOn f C) (hfi : InjOn f C)
    (hH : MapsTo f (C∩H) H) (hR : ∀ z∈C, z.im=0 → (f z).im=0)
    (hd : DifferentiableOn ℂ f (C∩H))
    (hloc : ∀ z∈C, z∉J → ∃ δ>0, ball z δ∩Hbar⊆C) :
    ∀ y∈f '' C, y∉f '' J → ∃ ε>0, ball y ε∩Hbar⊆f '' C := by
  rintro _ ⟨x,hx,rfl⟩ hne
  obtain ⟨δ,hδ,hball⟩ := hloc x hx (fun h => hne ⟨x,h,rfl⟩)
  obtain ⟨ε,hε,himg⟩ := relative_image_halfball hfc hfi hH hR (hCH hx) hδ hball
    (hd.mono fun z hz => ⟨hball ⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩,hz.2⟩)
  refine ⟨ε,hε,?_⟩
  intro z hz
  have hzH : z∈closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; exact hz.2
  have hzcl : z∈closure (ball (f x) ε∩H) := by
    rw [mem_closure_iff_nhds] at hzH ⊢
    intro U hU
    obtain ⟨w,hw,hH⟩ := hzH (U∩ball (f x) ε) (inter_mem hU (isOpen_ball.mem_nhds hz.1))
    exact ⟨w,hw.1,hw.2,hH⟩
  exact closure_minimal himg (hC.image_of_continuousOn hfc).isClosed hzcl

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.launch_cap_local_ball
#print axioms IGBlueprint.Lib.N4_1.image_cap_local_ball
