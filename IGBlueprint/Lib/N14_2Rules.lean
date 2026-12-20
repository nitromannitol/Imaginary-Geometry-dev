import IGBlueprint.Lib.N14_2Push

/-! Transport of the slit specifications, keeping the two weights in
their original order. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N3_2

theorem dilation_rule {k l r a : ℝ} (hk : 0 < k) (ha : 0 < a) (c : Curve) (ν : Measure Curve)
    (h : ∃ U f, IsComp c.traceᶜ U ∧ ChordChart f U (pt 0) pole ∧ ν = inChart f (adjLaw k l r)) :
    ∃ U f, IsComp (dilate ha c).traceᶜ U ∧ ChordChart f U (pt 0) pole ∧
      ν.map (dilate ha) = inChart f (adjLaw k l r) := by
  obtain ⟨U,f,hu,hf,rfl⟩ := h
  have hc := N17_2Rev.continuous_dilation ha
  refine ⟨_,_,?_,dilation_chart ha hf,?_⟩
  · change IsComp (c.map (dilation a)).traceᶜ (dilation a '' U)
    rw [N7_1C.trace_map c hc]
    exact component_image hu (dilationHomeo ha)
  · exact chart_post (P := adjLaw k l r) (ae_trace hk (ordered_adj l r)) hf.1.2 hc

theorem inversion_rule {k l r : ℝ} (hk : 0 < k) (ha : AdjacentReversal k l r)
    {c : Curve} (hc : c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) (ν : Measure Curve)
    (h : ∃ U f, IsComp c.traceᶜ U ∧ ChordChart f U (pt 0) pole ∧ ν = inChart f (adjLaw k l r)) :
    ∃ U f, IsComp (reverseInversion c).traceᶜ U ∧ ChordChart f U (pt 0) pole ∧
      ν.map reverseInversion = inChart f (adjLaw k l r) := by
  obtain ⟨U,f,hu,hf,rfl⟩ := h
  refine ⟨_,_,?_,inverted_chart hf (slit_excludes hu hc.1 hc.2.1),chart_star hk ha hf.1.2⟩
  change IsComp (starPath c).traceᶜ (antiExchange '' U)
  rw [trace_star]
  exact component_image hu inversionHomeo

end IGBlueprint.Lib.N14_2
