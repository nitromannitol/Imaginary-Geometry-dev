import IGBlueprint.Lib.N62_4RoomExtendPair

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N62_4

/-- An initial common launch strictly extends the retained mapped
prefixes, including the opening itself before a positive common prefix
has been established. -/
theorem extend_from_initial_launch {N : Nest} (hN : N.valid) {A B : Launch}
    (hA : A.valid N) (hB : B.valid N)
    {c₁ c₂ : Curve} (hc₁ : c₁.start=pt 0) (hc₂ : c₂.start=pt 0)
    (ht₁ : c₁.trace⊆closure half) (ht₂ : c₂.trace⊆closure half)
    (hseg : A.segment N c₁=B.segment N c₂)
    {F G : SphereMap} {K L : Set Sph} (hK : IsCompact K) (hL : IsCompact L)
    (hFc : ContinuousOn F K) (hGc : ContinuousOn G L)
    (hcK : c₁.trace⊆K) (hdL : c₂.trace⊆L)
    (hFi : InjOn F K) (hGi : InjOn G L)
    (hcN : ¬c₁.trace.Subsingleton) (hdN : ¬c₂.trace.Subsingleton)
    (hAm : MapsTo A.embed (closure (onSphere N.outer.inside)) K)
    (hBm : MapsTo B.embed (closure (onSphere N.outer.inside)) L)
    (hcoord : EqOn (F ∘ A.embed) (G ∘ B.embed) (closure (onSphere N.outer.inside)))
    {t u : ℝ} (ht : t∈Ico 0 1) (hu : u∈Ico 0 1)
    (havoid₁ : ∀ v∈Icc 0 t,c₁.run v∉A.embed '' N.inner.edge.trace)
    (havoid₂ : ∀ v∈Icc 0 u,c₂.run v∉B.embed '' N.inner.edge.trace)
    (hfin₁ : c₁.finish=pole) (hfin₂ : c₂.finish=pole) :
    let P := N17_2Chart.comp F c₁.rep hFc (fun z=>hcK (N17_2Chart.rep_mem_trace c₁ z))
    let Q := N17_2Chart.comp G c₂.rep hGc (fun z=>hdL (N17_2Chart.rep_mem_trace c₂ z))
    ∃ b∈Ioo (N4_3Rep.Phi P ⟨t,⟨ht.1,ht.2.le⟩⟩:ℝ) 1,
      ∃ e∈Ioo (N4_3Rep.Phi Q ⟨u,⟨hu.1,hu.2.le⟩⟩:ℝ) 1,
      (c₁.map F).part 0 b=(c₂.map G).part 0 e := by
  let v₀ := c₁.firstTime (A.embed '' N.inner.edge.trace)
  let w₀ := c₂.firstTime (B.embed '' N.inner.edge.trace)
  have hv₀ := launch_firstTime_lt_one hN hA hc₁ hfin₁ ht₁
  have hw₀ := launch_firstTime_lt_one hN hB hc₂ hfin₂ ht₂
  let P := N17_2Chart.comp F c₁.rep hFc (fun z=>hcK (N17_2Chart.rep_mem_trace c₁ z))
  let Q := N17_2Chart.comp G c₂.rep hGc (fun z=>hdL (N17_2Chart.rep_mem_trace c₂ z))
  obtain ⟨hPs,-,-,-,hP1,-,hPpart⟩ := N5_4.mapped_prefix_clock hK hcK hFc hFi hcN
  obtain ⟨hQs,-,-,-,hQ1,-,hQpart⟩ := N5_4.mapped_prefix_clock hL hdL hGc hGi hdN
  have hEdge : N.inner.edge.trace⊆closure (onSphere N.outer.inside) := by
    intro z hz
    apply N4_1.closure_inner_subset hN
    apply frontier_subset_closure
    rw [N4_1.frontier_of_valid hN.1]
    exact Or.inl hz
  have hEa := ((N4_1.isCompact_trace _).image_of_continuousOn (hA.2.2.1.mono hEdge)).isClosed
  have hEb := ((N4_1.isCompact_trace _).image_of_continuousOn (hB.2.2.1.mono hEdge)).isClosed
  have htv₀ := firstTime_gt_prefix hEa ht.2 havoid₁
  have huw₀ := firstTime_gt_prefix hEb hu.2 havoid₂
  let v' : unitInterval := ⟨v₀,ht.1.trans htv₀.le,hv₀.le⟩
  let w' : unitInterval := ⟨w₀,hu.1.trans huw₀.le,hw₀.le⟩
  have hEq₀ : (c₁.part 0 v₀).map F=(c₂.part 0 w₀).map G := by
    obtain ⟨hAtrace,hAeq⟩ := N4_1.launch_segment_map_spec hN hA hc₁ ht₁
    obtain ⟨hBtrace,hBeq⟩ := N4_1.launch_segment_map_spec hN hB hc₂ ht₂
    change (c₁.through _).map F=(c₂.through _).map G
    rw [←hAeq,←hBeq,N17_2Chart.map_map isClosed_closure.isCompact hK hAtrace hA.2.2.1 hAm hFc,
      N17_2Chart.map_map isClosed_closure.isCompact hL hBtrace hB.2.2.1 hBm hGc,
      N17_2Chart.map_congr hAtrace hcoord,hseg]
  refine ⟨N4_3Rep.Phi P v',⟨hPs htv₀,?_⟩,N4_3Rep.Phi Q w',⟨hQs huw₀,?_⟩,?_⟩
  · have h := hPs (show v'<1 from hv₀)
    rwa [hP1] at h
  · have h := hQs (show w'<1 from hw₀)
    rwa [hQ1] at h
  · rw [←hPpart v',←hQpart w']
    exact hEq₀

end IGBlueprint.Lib.N62_4
