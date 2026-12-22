import IGBlueprint.Lib.N38_2FinDefs

/-!
# Node 38.2: the cut at `-1`

`partStep`: `N38_1Fin.cut_data`, together with the end of the arc and the two sides as components of its complement. The
proof is the one of `cut_data`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_1Fin (Cell Fits join_parts arc_real arc_sub arc_pole)
open IGBlueprint.Lib.N15_8Fin (esc_trace comp_closed)
open IGBlueprint.Lib.N17_1Fin (parts land_of gap_half)
open IGBlueprint.Lib.N17_3Fin (chart_spec)
open IGBlueprint.Lib.N19_1Rep
open IGBlueprint.Lib.N19_3Fin (arcLaw law_step gap_ends_one piece_all nonneg_of_rd wq_nonneg)

attribute [-instance] curveTopology

/-- **The cut at `-1`, with the end of the arc and its sides.** -/
theorem partStep : PartStep := by
  intro K hK w hw hl
  have hK0 : 0 < K := by linarith
  obtain ⟨κ, hκ, hm, h1, h2, h3⟩ := law_step K hK w hw
  refine ⟨κ, hκ, hm, h1, ?_⟩
  have h4 : ∀ᵐ z ∂(chordal K w).map parts, pole ∉ z.2.trace :=
    (ae_map_iff (joint_law hK hw).1 (measurable_snd (N17_2Ends.isClosed_mem_trace pole).measurableSet.compl)).2
      ((N19_1Cor.fill_facts (by linarith) hw).mono fun c hc => (join_parts hc).2.2)
  rw [← h1] at h4
  have h5 := Measure.ae_ae_of_ae_compProd (h3.and (ae_of_ae_map measurable_snd.aemeasurable h4))
  filter_upwards [h2, h5] with a ⟨μ, ν, i1, i2, e1, hP, hF⟩ g1
  obtain ⟨z₀, ⟨hg, hfit⟩, -⟩ := g1.exists
  have hla := hg.1.land
  obtain ⟨y, hy, hf, hL⟩ := land_of hla
  have hpos := hg.1.pos hl
  obtain ⟨C, hC⟩ := gaps_single hfit hpos
  have hCm : C ∈ gaps a := by rw [hC]; rfl
  obtain ⟨he, hle⟩ := gap_ends_one hla hpos hCm
  have hs : StripChart C.chart C.U pole (pt 0) := by have := chart_spec hCm.1; rwa [he, hle] at this
  have hU : C.U ⊆ half := gap_half hCm
  have hc0 : 0 ≤ crit K := by unfold crit; linarith
  obtain ⟨u, hu, -, hlaw⟩ := hP.1 C hCm
  obtain ⟨u', hu', rfl⟩ := hF
  have hdj : ∀ U₁ U₂ : Region, IsComp (half \ a.trace) U₁ → IsComp (half \ a.trace) U₂ → U₁ ≠ U₂ → Disjoint U₁ U₂ :=
    fun U₁ U₂ k1 k2 hne => by
      by_contra hn
      exact hne (comp_eq k1 k2 (not_disjoint_iff_nonempty_inter.1 hn))
  have c1 := gap_comp hla hCm
  have c2 := dom_comp hla
  have hne := gap_ne_dom hfit.geo hCm
  have hμ : μ = chordIn C.chart K u := by
    rw [← hlaw]
    refine Measure.map_id.symm.trans (Measure.map_congr ?_)
    rw [e1] at g1
    filter_upwards [Measure.ae_ae_of_ae_prod g1] with p hp
    obtain ⟨q, ⟨hq, -⟩, -⟩ := hp.exists
    exact (piece_all ⟨hla, hq.2.2.order⟩ hC).symm
  refine ⟨y, C.chart, gg a, C.U, dom a, u, u', ⟨hU, dom_half hla, hs, gg_strip hla, hu.fill, hu'.fill,
    nonneg_of_rd hu hs hU dense_Dq hc0 fun q _ => wq_nonneg hl q,
    nonneg_of_rd hu' (gg_strip hla) (dom_half hla) dense_Dq le_rfl fun q _ => wq_nonneg hl q, hy,
    hdj _ _ c1 c2 hne, fun x hx hx' => ?_, fun t ht => gg_near hla ht.1 ht.2, fun x hx => arc_real hL hpos hx,
    arc_pole hL, arc_sub hL⟩, hf, c1, c2, by rw [← hμ]; exact e1, ?_⟩
  · refine arc_real hL hpos ?_
    by_contra hn
    obtain ⟨N, hN, hm, hs⟩ := near_real c1 hn hx
    obtain ⟨N', hN', hm', hs'⟩ := near_real c2 hn hx'
    obtain ⟨z, hz, hzh⟩ := mem_closure_iff.1 (N9_8.realPt_mem_closure_half x) _ (hN.inter hN') ⟨hm, hm'⟩
    exact hne (comp_eq c1 c2 ⟨z, hs ⟨hz.1, hzh⟩, hs' ⟨hz.2, hzh⟩⟩)
  · filter_upwards [g1] with z ⟨⟨k1, k2⟩, k3⟩
    have ho := k2.geo.order
    have hp := piece_all k2.geo hC
    have hcov := (ho.2.2.2.2.2.2.2.1.1 C hCm).2.2.2.2.1
    rw [hp] at hcov
    refine ⟨k2.meet, hcov, k2.inn, fun x hx => ho.2.2.2.2.2.2.2.2.1.1 ?_, k3⟩
    rw [esc_trace hL]; exact Or.inl hx

end IGBlueprint.Lib.N38_2Fin
