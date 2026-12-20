import IGBlueprint.Lib.N30_1Lift
import IGBlueprint.Lib.N59_2FiberUnique

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N59_2

/-- Compact cluster sets of filters with connected image bases are
preconnected. This applies even if the full boundary fiber is larger. -/
theorem preconnected_cluster {X Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {l : Filter X} [NeBot l] {f : X→Y} {K : Set Y}
    (hK : IsCompact K) (hfK : ∀ᶠ x in l,f x∈K)
    (hbase : ∀ U∈l,∃ V∈l,V⊆U ∧ IsPreconnected (f '' V)) :
    IsPreconnected (K∩{y | MapClusterPt y l f}) := by
  let C := K∩{y | MapClusterPt y l f}
  have hC : IsCompact C := hK.inter_right isClosed_setOfPred_clusterPt
  intro U V hU hV hcover hCU hCV
  by_contra hd
  have hdis : Disjoint (C∩U) (C∩V) := disjoint_left.2 (fun y hy hz => hd ⟨y,hy.1,hy.2,hz.2⟩)
  have hCU' : C∩U=C\V := by
    ext y
    constructor
    · exact fun hy => ⟨hy.1,fun h => hd ⟨y,hy.1,hy.2,h⟩⟩
    · exact fun hy => ⟨hy.1,(hcover hy.1).resolve_right hy.2⟩
  have hCV' : C∩V=C\U := by
    ext y
    constructor
    · exact fun hy => ⟨hy.1,fun h => hd ⟨y,hy.1,h,hy.2⟩⟩
    · exact fun hy => ⟨hy.1,(hcover hy.1).resolve_left hy.2⟩
  obtain ⟨U',V',hU',hV',hsubU,hsubV,hsep⟩ := SeparatedNhds.of_isCompact_isCompact
    (hCU' ▸ hC.diff hV) (hCV' ▸ hC.diff hU) hdis
  have hcover' : C⊆U'∪V' := fun y hy => (hcover hy).elim
    (fun h => Or.inl (hsubU ⟨hy,h⟩)) (fun h => Or.inr (hsubV ⟨hy,h⟩))
  have huv : f ⁻¹' (U'∪V')∈l := (hK.tendsto_nhdsSet_of_mapClusterPt hfK
    (fun y hy hcl => show y∈C from ⟨hy,hcl⟩)) ((hU'.union hV').mem_nhdsSet.mpr hcover')
  obtain ⟨W,hW,hWsub,hconn⟩ := hbase _ huv
  obtain ⟨y,hy⟩ := hCU
  obtain ⟨z,hz⟩ := hCV
  obtain ⟨a,haU,haW⟩ := (mapClusterPt_iff_frequently.mp hy.1.2 U' (hU'.mem_nhds (hsubU hy))).and_eventually hW |>.exists
  obtain ⟨b,hbV,hbW⟩ := (mapClusterPt_iff_frequently.mp hz.1.2 V' (hV'.mem_nhds (hsubV hz))).and_eventually hW |>.exists
  exact (disjoint_left.1 hsep (hconn.subset_left_of_subset_union hU' hV' hsep
    (image_subset_iff.2 hWsub) ⟨f a,mem_image_of_mem _ haW,haU⟩ (mem_image_of_mem _ hbW))) hbV

/-- A compactified lift converges whenever its limiting fiber contains
no nontrivial connected subsets. -/
theorem tendsto_lift_of_disconnected_fiber {X Y Z : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z] {l : Filter X} [NeBot l]
    {K : Set Y} {f : X→Y} {g : Y→Z} {p : Z}
    (hK : IsCompact K) (hfK : ∀ᶠ x in l,f x∈K)
    (hg : ContinuousOn g K) (hlim : Tendsto (g ∘ f) l (𝓝 p))
    (hbase : ∀ U∈l,∃ V∈l,V⊆U ∧ IsPreconnected (f '' V))
    (hdisc : ∀ C : Set Y, C⊆K∩g ⁻¹' {p} → IsPreconnected C → C.Subsingleton) :
    ∃ y∈K,g y=p ∧ Tendsto f l (𝓝 y) := by
  let C := K∩{y | MapClusterPt y l f}
  have hC : C⊆K∩g ⁻¹' {p} := by
    intro y hy
    have hle : 𝓝 y ⊓ map f l ≤ 𝓝[K] y :=
      le_inf inf_le_left (inf_le_right.trans (le_principal_iff.mpr (mem_map.mpr hfK)))
    haveI : NeBot (𝓝 y ⊓ map f l) := hy.2
    exact ⟨hy.1,tendsto_nhds_unique ((hg y hy.1).mono_left hle)
      ((tendsto_map'_iff.mpr hlim).mono_left inf_le_right)⟩
  have hsub := hdisc C hC (preconnected_cluster hK hfK hbase)
  obtain ⟨y,hyK,hy⟩ := hK.exists_mapClusterPt (le_principal_iff.mpr (mem_map.mpr hfK))
  refine ⟨y,hyK,(hC ⟨hyK,hy⟩).2,hK.tendsto_nhds_of_unique_mapClusterPt hfK ?_⟩
  intro z hzK hz
  exact hsub ⟨hzK,hz⟩ ⟨hyK,hy⟩

end IGBlueprint.Lib.N59_2
