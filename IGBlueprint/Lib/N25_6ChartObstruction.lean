import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N1_1Curve
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import Mathlib.Topology.Connected.Clopen

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- A continuous extension of a univalent half-plane uniformization
cannot send a source boundary point into the open target. -/
theorem extended_half_maps_frontier {F : SphereMap} {A : Region}
    (hF : Extended F half A) (hA : A⊆half) :
    MapsTo F (frontier half) (frontier A) := by
  have hfmem (z : ℂ) (hz : z∈H) : F (pt z)∈half :=
    hA (hF.1.2.2.1.mapsTo ⟨z,hz,rfl⟩)
  have hfpt (z : ℂ) (hz : z∈H) : pt (localCoord F z)=F (pt z) := by
    obtain ⟨y,hy,he⟩ := hfmem z hz
    simp [localCoord,←he,value]
    rfl
  have hd : DifferentiableOn ℂ (localCoord F) H := by
    intro z hz
    exact (hF.1.2.2.2.2 z ⟨z,hz,rfl⟩
      (fun he=>N1_1.pole_not_mem_half (he ▸ hfmem z hz))).differentiableWithinAt
  have hi : InjOn (localCoord F) H := by
    intro z hz w hw he
    exact OnePoint.coe_injective (hF.1.2.2.1.injOn ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
      ((hfpt z hz).symm.trans ((congrArg pt he).trans (hfpt w hw))))
  let g := QuantumZipper.CA.univalentOPH QuantumZipper.isOpen_H hd hi
  intro q hq
  have hqcl := frontier_subset_closure hq
  have hFqcl : F q∈closure A := by
    have he := hF.2.image_closure (mem_image_of_mem F hqcl)
    rwa [hF.1.2.2.1.image_eq] at he
  rw [hF.1.2.1.1.frontier_eq]
  refine ⟨hFqcl,?_⟩
  intro hFq
  obtain ⟨v,hv,he⟩ := hA hFq
  obtain ⟨w,hw,hFw⟩ := hF.1.2.2.1.surjOn hFq
  obtain ⟨u,hu,rfl⟩ := hw
  have hvValue : value (F q)=v := by rw [←he];rfl
  have hgT : value (F q)∈g.target := by
    change value (F q)∈(localCoord F) '' H
    exact ⟨u,hu,congrArg value hFw⟩
  have hqlim : Tendsto F (𝓝[half] q) (𝓝 (F q)) :=
    ((hF.2 q hqcl).mono subset_closure).tendsto
  have hvlim : Tendsto (value ∘ F) (𝓝[half] q) (𝓝 (value (F q))) := by
    exact ((show ContinuousAt value (F q) from he ▸ N1_1.continuousAt_value v).tendsto).comp hqlim
  have hInvlim : Tendsto (fun p=>pt (g.symm (value (F p)))) (𝓝[half] q)
      (𝓝 (pt (g.symm (value (F q))))) :=
    OnePoint.continuous_coe.continuousAt.tendsto.comp
      (((g.symm.continuousOn.continuousAt (g.open_target.mem_nhds hgT)).tendsto).comp hvlim)
  have hInv : (fun p=>pt (g.symm (value (F p))))=ᶠ[𝓝[half] q] id := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    obtain ⟨z,hz,rfl⟩ := hp
    exact congrArg pt (g.left_inv hz)
  haveI : NeBot (𝓝[half] q) := mem_closure_iff_nhdsWithin_neBot.mp hqcl
  have hqEq := tendsto_nhds_unique (hInvlim.congr' hInv)
    (nhdsWithin_le_nhds (s:=half) (a:=q))
  have hqhalf : q∈half := hqEq ▸ ⟨g.symm (value (F q)),g.map_target hgT,rfl⟩
  exact (N1_1.isOpen_half.frontier_eq ▸ hq).2 hqhalf

/-- An entirely interior compact trace and the original half-plane
boundary cannot both be accesses of one extended half-plane chart of
a component of its complement. -/
theorem no_chordChart_interior_trace {K A : Region} (hK : IsClosed K)
    (hKH : K⊆half) (hA : IsComp (half\K) A)
    {c y : Sph} (hc : c∈K) (hy : y∈frontier half)
    {F : SphereMap} (hF : ChordChart F A c y) : False := by
  have hAh : A⊆half := (SphereTopology.isComp_subset hA).trans sdiff_subset
  have hB : MapsTo F (frontier half) (frontier A) :=
    extended_half_maps_frontier hF.1 hAh
  have hFr : frontier A⊆K∪frontier half := by
    intro w hw
    by_cases hwK : w∈K
    · exact Or.inl hwK
    · right
      have hclosed := closure_mono hAh (frontier_subset_closure hw)
      have hn : w∉half := fun hwh=>
        SphereTopology.frontier_subset_compl_of_isComp (N1_1.isOpen_half.sdiff hK) hA hw
          ⟨hwh,hwK⟩
      rw [N1_1.isOpen_half.frontier_eq]
      exact ⟨hclosed,hn⟩
  let Y := F '' frontier half
  have hY : IsPreconnected Y := N17_2Far.isPreconnected_frontier_half.image F
    (hF.1.2.mono frontier_subset_closure)
  have hYsub : Y⊆K∪frontier half := image_subset_iff.2 (fun p hp=>hFr (hB hp))
  have hDis : Y∩(K∩frontier half)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro p hp
    exact (N1_1.isOpen_half.frontier_eq ▸ hp.2.2).2 (hKH hp.2.1)
  have hcY : c∈Y := ⟨pt 0,by simpa using N17_2Far.pt_real_mem 0,hF.2.1⟩
  have hyY : y∈Y := ⟨pole,N17_2Far.pole_mem_frontier,hF.2.2⟩
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hY) K (frontier half)
      hK isClosed_frontier hYsub hDis with h|h
  · exact (N1_1.isOpen_half.frontier_eq ▸ hy).2 (hKH (h hyY))
  · exact (N1_1.isOpen_half.frontier_eq ▸ h hcY).2 (hKH hc)

end IGBlueprint.Lib.N25_6
