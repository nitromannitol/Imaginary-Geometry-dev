import Mathlib.Analysis.Normed.Module.Convex

/-! At a boundary contact, a lift approaching through connected intervals has a unique limit
if the extended chart has a finite fiber there. -/

set_option autoImplicit false

open Set Filter Topology

namespace IGBlueprint.Lib.N30_1Lift

/-- In a compact set, a cluster set contained in a finite set is a singleton if the filter
has a basis with preconnected images. -/
theorem tendsto_of_finite_cluster {X Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {l : Filter X} [NeBot l] {f : X → Y} {K E : Set Y}
    (hK : IsCompact K) (hfK : ∀ᶠ x in l, f x ∈ K) (hE : E.Finite)
    (hcluster : ∀ y ∈ K, MapClusterPt y l f → y ∈ E)
    (hbase : ∀ U ∈ l, ∃ V ∈ l, V ⊆ U ∧ IsPreconnected (f '' V)) :
    ∃ y ∈ K ∩ E, Tendsto f l (𝓝 y) := by
  obtain ⟨y, hyK, hy⟩ := hK.exists_mapClusterPt (le_principal_iff.mpr (mem_map.mpr hfK))
  have hyE := hcluster y hyK hy
  refine ⟨y, ⟨hyK, hyE⟩, hK.tendsto_nhds_of_unique_mapClusterPt hfK ?_⟩
  intro z hzK hz
  by_contra hzy
  have hzE := hcluster z hzK hz
  obtain ⟨U, V, hU, hV, hyU, hEV, hUV⟩ := SeparatedNhds.of_finite
    (finite_singleton y) (hE.sdiff (t := {y})) (disjoint_sdiff_right : Disjoint {y} (E \ {y}))
  have hyU' : y ∈ U := hyU (mem_singleton y)
  have hzV : z ∈ V := hEV ⟨hzE, hzy⟩
  have hcover : E ⊆ U ∪ V := by
    intro w hw
    by_cases hw' : w = y
    · exact Or.inl (hw' ▸ hyU')
    · exact Or.inr (hEV ⟨hw, hw'⟩)
  have huv : f ⁻¹' (U ∪ V) ∈ l := (hK.tendsto_nhdsSet_of_mapClusterPt hfK hcluster)
    ((hU.union hV).mem_nhdsSet.mpr hcover)
  obtain ⟨W, hW, hWsub, hpre⟩ := hbase _ huv
  have hWU : (f '' W ∩ U).Nonempty := by
    obtain ⟨w, hwU, hwW⟩ := (mapClusterPt_iff_frequently.mp hy U (hU.mem_nhds hyU')).and_eventually hW |>.exists
    exact ⟨f w, mem_image_of_mem _ hwW, hwU⟩
  obtain ⟨w, hwV, hwW⟩ := (mapClusterPt_iff_frequently.mp hz V (hV.mem_nhds hzV)).and_eventually hW |>.exists
  have himg : f '' W ⊆ U ∪ V := image_subset_iff.mpr hWsub
  exact disjoint_left.mp hUV
    (hpre.subset_left_of_subset_union hU hV hUV himg hWU (mem_image_of_mem f hwW)) hwV

/-- A finite fiber forces convergence whenever the lifting filter has
a basis whose images under the lift are preconnected. -/
theorem tendsto_lift_of_connected_basis {X Y Z : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z] {l : Filter X} [NeBot l]
    {K : Set Y} {f : X → Y} {g : Y → Z} {p : Z}
    (hK : IsCompact K) (hfK : ∀ᶠ x in l, f x ∈ K)
    (hg : ContinuousOn g K) (hlim : Tendsto (g ∘ f) l (𝓝 p))
    (hfinite : (K ∩ g ⁻¹' {p}).Finite)
    (hbase : ∀ U ∈ l, ∃ V ∈ l, V ⊆ U ∧ IsPreconnected (f '' V)) :
    ∃ y ∈ K, g y = p ∧ Tendsto f l (𝓝 y) := by
  have hcluster : ∀ y ∈ K, MapClusterPt y l f → y ∈ K ∩ g ⁻¹' {p} := by
    intro y hyK hy
    have hle : 𝓝 y ⊓ map f l ≤ 𝓝[K] y :=
      le_inf inf_le_left (inf_le_right.trans (le_principal_iff.mpr (mem_map.mpr hfK)))
    have : NeBot (𝓝 y ⊓ map f l) := hy
    exact ⟨hyK, tendsto_nhds_unique ((hg y hyK).mono_left hle)
      ((tendsto_map'_iff.mpr hlim).mono_left inf_le_right)⟩
  obtain ⟨y, hy, hyLim⟩ := tendsto_of_finite_cluster hK hfK hfinite hcluster hbase
  exact ⟨y, hy.1, hy.2.2, hyLim⟩

/-- If the image of a lift converges and the limiting fiber in the compact chart closure is
finite, the lift also converges along any convex part of its time domain. -/
theorem tendsto_lift {Y Z : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z] {S : Set ℝ} {t : ℝ}
    {K : Set Y} {f : ℝ → Y} {g : Y → Z} {p : Z} (hS : Convex ℝ S)
    (ht : t ∈ closure S) (hK : IsCompact K) (hfK : MapsTo f S K) (hf : ContinuousOn f S)
    (hg : ContinuousOn g K) (hlim : Tendsto (g ∘ f) (𝓝[S] t) (𝓝 p))
    (hfinite : (K ∩ g ⁻¹' {p}).Finite) :
    ∃ y ∈ K, g y = p ∧ Tendsto f (𝓝[S] t) (𝓝 y) := by
  have : NeBot (𝓝[S] t) := mem_closure_iff_nhdsWithin_neBot.mp ht
  refine tendsto_lift_of_connected_basis hK (mem_of_superset self_mem_nhdsWithin hfK)
    hg hlim hfinite ?_
  intro U hU
  obtain ⟨r, hr, hsub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp hU
  exact ⟨Metric.ball t r ∩ S, Metric.nhdsWithin_basis_ball.mem_iff.mpr ⟨r, hr, subset_rfl⟩,
    hsub, ((convex_ball t r).inter hS).isPreconnected.image f (hf.mono inter_subset_right)⟩

end IGBlueprint.Lib.N30_1Lift
