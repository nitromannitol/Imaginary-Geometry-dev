import IGBlueprint.Lib.N25_6TerminalOpeningPrefix
import IGBlueprint.Lib.N25_6FixedChartTerminal

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped unitInterval
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N5_4

/-- All compact test graphs of a fixed earlier history are used on
one common two-ended comparison law. Arbitrarily late compact prefixes
of any successful tail then land at the actual reference point 1.
The tail and its successful caps need no measurable selector. -/
theorem terminal_graph_of_compact_tests {U : Window} {p : Seed} (hp : p.good)
    {w : Word} (hw : w.ready) {o : Opening} {s : ℝ}
    {ι : Type} [Countable ι] (N : ι→Nest) (B : ι→Launch) (j : ι→ℕ)
    (hUse : ∀ i,(N i).valid∧(B i).valid (N i)∧o.model.matchesOn (N i) p.q (B i)∧(B i).word=w)
    {μ : Measure (MaxPair U)}
    (hTest : ∀ i,o.tested (N i) p.q ((μ.map (maxLevelRead (j i))).map (o.fromExit (N i) p s)))
    (hMeas : ∀ i,AEMeasurable (o.fromExit (N i) p s) (μ.map (maxLevelRead (j i))))
    {Success : MaxPair U→Prop}
    (hCover : ∀ᵐ x∂μ,Success x→∃ γ : ℝ→Sph,
      ContinuousOn γ unitInterval∧InjOn γ unitInterval∧γ 0=pt 0∧γ 1=realPt 1∧MapsTo γ (Ioo 0 1) half∧
      ∀ a∈Ioo (0:ℝ) 1,∃ t∈Ioo a 1,∃ i,
        ((o.fromExit (N i) p s (maxLevelRead (j i) x)).1).map (B i).embed=
          Curve.ofFun (fun v=>γ (t*v)))
    {P : Measure (MaxPair U×HField)} (hP₁ : P.map Prod.fst=μ)
    (hP₂ : P.map Prod.snd≪w.field p.q)
    (hRead : ∀ i,∀ᵐ x∂P,
      (o.fromExit (N i) p s (maxLevelRead (j i) x.1)).2=(B i).localField (N i) p.q x.2) :
    ∀ᵐ x∂P,Success x.1→FreshLanding (graphPath p.q w x.2) 1 := by
  have hGraphs : ∀ᵐ x∂P,∀ i,
      (o.fromExit (N i) p s (maxLevelRead (j i) x.1)).1=(B i).segment (N i) (graphPath p.q w x.2) := by
    rw [ae_all_iff]
    intro i
    obtain ⟨hN,hB,hMatch,hWord⟩:=hUse i
    have hP₂' : P.map Prod.snd≪(B i).word.field p.q:=hWord.symm ▸ hP₂
    have h:=terminal_common_cap_graph (hTest i) hB hMatch hP₁ hP₂' (hMeas i) (hRead i) hp
    rw [hWord] at h
    exact h
  have hGeom := ae_of_ae_map (μ:=P) measurable_snd.aemeasurable
    (hP₂.ae_le (ae_graph_geom hp.1 hw.1))
  have hCover' := ae_of_ae_map (μ:=P) measurable_fst.aemeasurable (hP₁.symm ▸ hCover)
  filter_upwards [hGraphs,hGeom,hCover'] with x hG hGeom hC hx
  obtain ⟨γ,hγ,hγi,h0,h1,hH,hCaps⟩:=hC hx
  apply terminal_of_raw_prefixes hγ hγi h0 h1 hH
  intro a ha
  obtain ⟨t,ht,i,he⟩:=hCaps a ha
  obtain ⟨hN,hB,hMatch,hWord⟩:=hUse i
  refine ⟨t,ht,?_⟩
  rw [←he,hG i,segment_map_embed hN hB hGeom.1 hGeom.2]
  exact ⟨_,⟨N2_9.firstTime_nonneg _ _,N2_9.firstTime_le_one _ _⟩,rfl⟩

end IGBlueprint.Lib.N25_6
