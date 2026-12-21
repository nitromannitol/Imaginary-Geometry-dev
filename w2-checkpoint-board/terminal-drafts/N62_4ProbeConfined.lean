import IGBlueprint.Lib.N5_2PocketSafe
import IGBlueprint.Lib.N6_6Region

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N62_4

/-- A probe rooted on the open base of a pocket remains in the closed
pocket up to its first point on the holder. Real-boundary contacts are
allowed throughout the prefix. -/
theorem prefix_in_pocket {c d : Curve} {p : Pocket} (hp : p.ofChord c)
    (hd : d.trace⊆closure half) (hstart : d.start∈p.base)
    {t : ℝ} (ht : t∈Ioc 0 1) (hbefore : ∀ r∈Ico 0 t,d.run r∉c.trace) :
    d.run '' Icc 0 t ⊆ closure (onSphere p.dom) := by
  let U : Set ℝ := {r | d.run r∈onSphere p.dom∪p.base}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.2
    intro r hr
    obtain ⟨V,hVo,hrV,hsub⟩ := N5_2.pocket_safe_nhds hp hr
    refine Filter.mem_of_superset ((hVo.preimage (N17_2Window.continuous_run d)).mem_nhds hrV) ?_
    intro s hs
    exact hsub ⟨hs,hd (N9_8.run_mem_trace d s)⟩
  have hsafe : U⊆d.run ⁻¹' closure (onSphere p.dom) := by
    intro r hr
    rcases hr with hr|hr
    · exact subset_closure hr
    · exact N6_6Region.base_closure hp hr
  have hclosed : IsClosed (d.run ⁻¹' closure (onSphere p.dom)) :=
    isClosed_closure.preimage (N17_2Window.continuous_run d)
  have hcl := closure_minimal hsafe hclosed
  have h0 : 0∈Ico (0:ℝ) t ∩ U := ⟨⟨le_rfl,ht.1⟩,Or.inr hstart⟩
  have hprefix : Ico (0:ℝ) t⊆U := by
    apply isPreconnected_Ico.subset_of_closure_inter_subset hU ⟨0,h0⟩
    rintro r ⟨hr,hr'⟩
    rcases N6_6Region.closed_cases hp (hcl hr) with h|h|⟨q,hq,he⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact (hbefore r hr' (he ▸ N9_8.run_mem_trace c q)).elim
  have hlast : Icc (0:ℝ) t ⊆ d.run ⁻¹' closure (onSphere p.dom) := by
    rw [←closure_Ico ht.1.ne]
    exact closure_minimal (hprefix.trans hsafe) hclosed
  rintro _ ⟨r,hr,rfl⟩
  exact hlast hr

end IGBlueprint.Lib.N62_4
