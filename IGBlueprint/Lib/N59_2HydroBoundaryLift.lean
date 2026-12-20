import IGBlueprint.Lib.N59_2FreshFromBasis
import IGBlueprint.Lib.N59_2ConnectedCluster
import Mathlib.Topology.ExtendFrom

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
namespace IGBlueprint.Lib.N59_2
open InteractingSLE QuantumZipper

/-- A physical collar in the exterior of a compactified hydro chart has
continuous inverse boundary lifts provided its real diameter stays on
the finite physical boundary. Connected approaching half-disks select
one point of the boundary fiber. -/
theorem hydro_boundary_lift {f : SphereMap} {E : Set ℂ}
    (hf : Extended f half (pt '' E)) (hPole : f pole=pole)
    {g : SphereMap} (hg : ContinuousOn g (pt '' E))
    (hgmap : MapsTo g (pt '' E) half) (hInv : ∀ z∈pt '' E,f (g z)=z)
    {x ε : ℝ} {P : ℂ→Sph}
    (hP : ContinuousOn P (Hbar∩ball (x:ℂ) ε))
    (hPmap : MapsTo P (H∩ball (x:ℂ) ε) (pt '' E))
    (hPfin : ∀ z∈Hbar∩ball (x:ℂ) ε,P z≠pole)
    (hPboundary : ∀ z∈ball (x:ℂ) ε,z.im=0 → P z∉pt '' E) :
    ∃ G : ℂ→ℂ, ContinuousOn G (Hbar∩ball (x:ℂ) ε) ∧
      EqOn G (value ∘ g ∘ P) (H∩ball (x:ℂ) ε) ∧
      (∀ z∈Hbar∩ball (x:ℂ) ε,f (pt (G z))=P z) ∧
      (∀ z∈ball (x:ℂ) ε,z.im=0 → (G z).im=0) := by
  let V := H∩ball (x:ℂ) ε
  let W := Hbar∩ball (x:ℂ) ε
  let Q := g ∘ P
  have hVW : V⊆W := fun z hz => ⟨(show 0<z.im from hz.1).le,hz.2⟩
  have hQc : ContinuousOn Q V := hg.comp (hP.mono hVW) hPmap
  have hQm : MapsTo Q V half := hgmap.comp hPmap
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hWcl : W⊆closure V := by
    intro z hz
    have hzH : z∈closure H := by change z∈closure QuantumZipper.H; rw [CA.Car.closure_H_eq_Hbar]; exact hz.1
    haveI : NeBot (𝓝[H] z) := mem_closure_iff_nhdsWithin_neBot.1 hzH
    apply mem_closure_iff_nhdsWithin_neBot.2
    change NeBot (𝓝[H∩ball (x:ℂ) ε] z)
    rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz.2))]
    infer_instance
  have hlim (z : ℂ) (hz : z∈W) : ∃ p∈closure half,f p=P z ∧ Tendsto Q (𝓝[V] z) (𝓝 p) := by
    by_cases hzH : z∈H
    · have hzV : z∈V := ⟨hzH,hz.2⟩
      exact ⟨Q z,subset_closure (hQm hzV),hInv _ (hPmap hzV),(hQc z hzV).tendsto⟩
    · have hz0 : z.im=0 := le_antisymm (not_lt.1 hzH) hz.1
      haveI : NeBot (𝓝[V] z) := mem_closure_iff_nhdsWithin_neBot.1 (hWcl hz)
      have hP' : Tendsto (f ∘ Q) (𝓝[V] z) (𝓝 (P z)) := by
        apply ((hP z hz).mono hVW).tendsto.congr'
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hInv _ (hPmap ht)).symm
      refine tendsto_lift_of_disconnected_fiber hK (mem_of_superset self_mem_nhdsWithin (hQm.mono_right subset_closure)) hf.2 hP' ?_ ?_
      · intro U hU
        obtain ⟨r,hr,hsub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.1 hU
        refine ⟨ball z r∩V,Metric.nhdsWithin_basis_ball.mem_iff.2 ⟨r,hr,subset_rfl⟩,hsub,?_⟩
        exact ((convex_ball z r).inter ((convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_ball _ _))).isPreconnected.image Q (hQc.mono inter_subset_right)
      · intro C hC hc
        exact hydro_fiber_connected_subsingleton hf hPole (hPfin z hz) (hPboundary z hz.2 hz0) hC hc
  let L : ℂ→Sph := extendFrom V Q
  have hLc : ContinuousOn L W := continuousOn_extendFrom hWcl (fun z hz => by obtain ⟨p,hp,he,ht⟩ := hlim z hz; exact ⟨p,ht⟩)
  have hLV : EqOn L Q V := extendFrom_extends hQc
  have hLf (z : ℂ) (hz : z∈W) : L z∈closure half ∧ f (L z)=P z := by
    obtain ⟨p,hp,he,ht⟩ := hlim z hz
    have hh : L z=p := extendFrom_eq (hWcl hz) ht
    rw [hh]
    exact ⟨hp,he⟩
  have hLfin (z : ℂ) (hz : z∈W) : L z≠pole := by
    intro h
    have he := (hLf z hz).2
    rw [h,hPole] at he
    exact hPfin z hz he.symm
  refine ⟨value ∘ L,?_,?_,?_,?_⟩
  · exact (fun z hz => (N4_5.continuousAt_value (hLfin z hz)).comp_continuousWithinAt (hLc z hz))
  · intro z hz
    change value (L z)=value (Q z)
    rw [hLV hz]
  · intro z hz
    change f (pt (value (L z)))=P z
    rw [N4_5.pt_value' (hLfin z hz)]
    exact (hLf z hz).2
  · intro z hz hz0
    have hzW : z∈W := ⟨hz0.ge,hz⟩
    have hb : L z∈frontier half := by
      rw [N1_1.isOpen_half.frontier_eq]
      exact ⟨(hLf z hzW).1,fun h => hPboundary z hz hz0 ((hLf z hzW).2 ▸ hf.1.2.2.1.mapsTo h)⟩
    obtain ⟨y,hy⟩ := (N17_2Far.frontier_half_cases hb).resolve_left (hLfin z hzW)
    change (value (L z)).im=0
    rw [hy]
    exact Complex.ofReal_im y

end IGBlueprint.Lib.N59_2
