import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N4_1SegmentMap
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.N1_1Mirror

/-! On a common full-field comparison, the launch graph clause
identifies the actual physical segments in each fixed buffered cap. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N5_4

theorem graph_agreement_field {k : ℝ} (hk : 0 < k) {N : Nest} {A : Launch}
    (hw : A.word.ordered) {G : Fld N.middle.inside → Curve}
    (h : A.agreement N k G) :
    ∀ᵐ H ∂A.word.field k, G (A.localField N k H) = A.segment N (graphPath k A.word H) := by
  obtain ⟨hGm,hG⟩ := fieldGraph_graphPath hk hw
  let Φ := fun g : HField => (graphPath k A.word g,g)
  have hΦm : Measurable Φ := hGm.prodMk measurable_id
  have he : (A.word.field k).map Φ = paired k A.word := by
    rw [← N4_1.paired_snd' hk hw,Measure.map_map hΦm measurable_snd]
    conv_rhs => rw [← Measure.map_id (μ := paired k A.word)]
    apply Measure.map_congr
    filter_upwards [hG] with p hp
    show (graphPath k A.word p.2,p.2) = p
    rw [hp]
  have hae := h.1
  rw [← he] at hae
  exact ae_of_ae_map hΦm.aemeasurable hae

theorem segment_trace_closed {N : Nest} (hN : N.valid) {A : Launch} (hA : A.valid N)
    {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) :
    (A.segment N c).trace ⊆ closure (onSphere N.outer.inside) :=
  (N4_1.launch_segment_map_spec hN hA h0 hc).1

theorem segment_map_embed {N : Nest} (hN : N.valid) {A : Launch} (hA : A.valid N)
    {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) :
    (A.segment N c).map A.embed = c.through (A.embed '' N.inner.edge.trace) :=
  (N4_1.launch_segment_map_spec hN hA h0 hc).2

theorem ae_graph_geom {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ H ∂w.field k, (graphPath k w H).start = pt 0 ∧
      (graphPath k w H).trace ⊆ closure half := by
  obtain ⟨hGm,hG⟩ := fieldGraph_graphPath hk hw
  rw [← N4_1.paired_snd' hk hw]
  have hm : MeasurableSet {H : HField | (graphPath k w H).start = pt 0 ∧
      (graphPath k w H).trace ⊆ closure half} :=
    ((N4_3Start.measurableSet_start (pt 0)).inter
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).preimage hGm
  apply (ae_map_iff measurable_snd.aemeasurable hm).2
  filter_upwards [hG,N4_1.ae_paired_geom hk hw] with p hp hg
  rwa [hp]

/-- Any matched two launches whose coordinate fields agree on the
coupled samples have the same physical cut after chart composition. -/
theorem ae_mapped_cap_prefix {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k)
    {N : Nest} (hN : N.valid) {A B : Launch} {F : SphereMap}
    (hA : A.valid N) (hB : B.valid N) (hmatch : A.matchesOn N k B)
    (hF : ContinuousOn F (closure half))
    (hBhalf : MapsTo B.embed (closure (onSphere N.outer.inside)) (closure half))
    (hcomp : EqOn A.embed (F ∘ B.embed) (closure (onSphere N.outer.inside)))
    {P : Measure (HField × HField)}
    (hP₁ : P.map Prod.fst = B.word.field k) (hP₂ : P.map Prod.snd ≪ A.word.field k)
    (hfield : ∀ᵐ z ∂P, B.localField N k z.1 = A.localField N k z.2) :
    ∀ᵐ z ∂P, ((graphPath k B.word z.1).through (B.embed '' N.inner.edge.trace)).map F =
      (graphPath k A.word z.2).through (A.embed '' N.inner.edge.trace) := by
  obtain ⟨_,G,_,hGa,hGb⟩ := h41 N A B hN hA hB hmatch
  have hGa' := ae_of_ae_map (μ := P) measurable_snd.aemeasurable
    (hP₂.ae_le (graph_agreement_field hk hA.1.1 hGa))
  have hGb' := ae_of_ae_map (μ := P) measurable_fst.aemeasurable
    (by rw [hP₁]; exact graph_agreement_field hk hB.1.1 hGb)
  have hgeom₁ := ae_of_ae_map (μ := P) measurable_fst.aemeasurable
    (by rw [hP₁]; exact ae_graph_geom hk hB.1.1)
  have hgeom₂ := ae_of_ae_map (μ := P) measurable_snd.aemeasurable
    (hP₂.ae_le (ae_graph_geom hk hA.1.1))
  filter_upwards [hGa',hGb',hgeom₁,hgeom₂,hfield] with z hga hgb hg₁ hg₂ hread
  have he := congrArg G hread
  rw [hgb,hga] at he
  have htr := segment_trace_closed hN hB hg₁.1 hg₁.2
  rw [← segment_map_embed hN hB hg₁.1 hg₁.2,
    N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact
      htr hB.2.2.1 hBhalf hF,← N17_2Chart.map_congr htr hcomp,he,
    segment_map_embed hN hA hg₂.1 hg₂.2]

end IGBlueprint.Lib.N5_4
