import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N59_2

/-- A continuous chart injective on a compact arc and locally injective at
each point of the arc is injective on some open neighborhood of the arc. -/
theorem exists_injOn_thickening {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} {f : X→Y} (hK : IsCompact K) (hi : InjOn f K)
    (hc : ∀ x∈K,ContinuousAt f x)
    (hloc : ∀ x∈K,∃ U∈𝓝 x,InjOn f U) :
    ∃ r>0, InjOn f (Metric.thickening r K) := by
  let B : Set (X×X) := {p | p.1≠p.2 ∧ f p.1=f p.2}
  have havoid : K×ˢK⊆(closure B)ᶜ := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [mem_compl_iff]
    by_cases h : x=y
    · subst y
      obtain ⟨U,hU,hUi⟩ := hloc x hx
      have hn : U×ˢU∈𝓝 (x,x) := by
        rw [nhds_prod_eq]
        exact prod_mem_prod hU hU
      intro hcl
      obtain ⟨⟨u,v⟩,⟨hu,hv⟩,huv⟩ := mem_closure_iff_nhds.1 hcl _ hn
      exact huv.1 (hUi hu hv huv.2)
    · have hne : f x≠f y := fun e => h (hi hx hy e)
      have hcont : ContinuousAt (fun p : X×X => (f p.1,f p.2)) (x,y) :=
        ((hc x hx).comp continuous_fst.continuousAt).prodMk ((hc y hy).comp continuous_snd.continuousAt)
      have hn : ∀ᶠ p in 𝓝 (x,y),f p.1≠f p.2 :=
        hcont.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds hne)
      intro hcl
      obtain ⟨p,hpne,hpB⟩ := mem_closure_iff_nhds.1 hcl _ hn
      exact hpne hpB.2
  obtain ⟨r,hr,hrsub⟩ := (hK.prod hK).exists_cthickening_subset_open isClosed_closure.isOpen_compl havoid
  refine ⟨r,hr,fun x hx y hy he => ?_⟩
  obtain ⟨x₀,hx₀,hdx⟩ := mem_thickening_iff.1 hx
  obtain ⟨y₀,hy₀,hdy⟩ := mem_thickening_iff.1 hy
  have hp : (x,y)∈Metric.thickening r (K×ˢK) :=
    mem_thickening_iff.2 ⟨(x₀,y₀),⟨hx₀,hy₀⟩,by rw [Prod.dist_eq,max_lt_iff]; exact ⟨hdx,hdy⟩⟩
  by_contra hne
  exact hrsub (Metric.thickening_subset_cthickening r _ hp) (subset_closure ⟨hne,he⟩)

end IGBlueprint.Lib.N59_2
