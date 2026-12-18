import IGBlueprint.Lib.N14_1PocketGraphLaw

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- The physical chord law is independent of the positive scaling relating
two admissible charts, with the force positions scaled in the source. -/
theorem inChart_dilated_word {k : ℝ} (hk : 0 < k) {v : Word} (hv : v.ordered)
    {a : ℝ} (ha : 0 < a) {f g : SphereMap} (hf : ContinuousOn f (closure half))
    (he : EqOn g (f ∘ dilation a) (closure half)) :
    inChart g (chordal k v) = inChart f (chordal k (N61_1.wdil a v)) := by
  have hd := N17_2Rev.continuous_dilation ha
  rw [N61_1.chordal_wdil' hk hv ha,inChart,inChart,
    AEMeasurable.map_map_of_aemeasurable ?_
      (N17_2Chart.continuous_mapCurve hd).measurable.aemeasurable]
  · refine Measure.map_congr ?_
    filter_upwards [N3_2.ae_trace hk hv] with c hc
    show c.map g = (c.map (dilation a)).map f
    rw [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hc
      hd.continuousOn (N15_6P.dil_closure ha) hf]
    exact N17_2Chart.map_congr hc he
  · rw [← N61_1.chordal_wdil' hk hv ha]
    exact aemeasurable_map_chordal hk (N61_1.ordered_wdil ha hv) hf

theorem pocket_atReal_dilated {p : Pocket} {g : SphereMap} {a : ℝ} (ha : 0 < a)
    (he : EqOn g (p.chart ∘ dilation a) (closure half)) (x : ℝ) :
    p.atReal x = phiL g (x/a) := by
  have e : g (realPt (x/a)) = p.chart (realPt x) := by
    rw [he (N9_8.realPt_mem_closure_half _)]
    show p.chart (dilation a (realPt (x/a))) = _
    rw [N61_1.dilation_realPt]
    congr 2
    field_simp
  show (value (p.chart (realPt x))).re = (value (g (realPt (x/a)))).re
  rw [e]

/-- The exact legal word in the chosen right pocket generates the physical
right shore law. -/
theorem right_shoreLaw_of_read {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {c : Curve} (hc : N4_5I.Good c) (hav : Disjoint c.realTrace Side.right.ray)
    {q : Pocket} (hq : q.ofChord c) (hs : q.side = .right) {a : ℝ} (ha : 0 < a)
    (he : EqOn (betweenChart c (alongRay .right)) (q.chart ∘ dilation a) (closure half))
    {v : Word} (hv : q.readsWord w v 0) :
    shoreLaw k w c (alongRay .right) false true = inChart q.chart (chordal k v) := by
  obtain ⟨U,hgU,_,hgr⟩ := betweenChart_spec_right hc hav
  let g := betweenChart c (alongRay .right)
  let W : Word := ⟨[],w.rechart g .right⟩
  have hW : W.ordered := ordered_rechart_right hgU hgr hw
  have heq : shoreLaw k w c (alongRay .right) false true = inChart q.chart (chordal k (N61_1.wdil a W)) :=
    inChart_dilated_word hk hW ha hq.2.2.2.2.1.1.1.2 he
  have hpos {r : ℝ} (hr : 0 < r) : (N61_1.wdil a W).cum .right r = v.cum .right r := by
    rw [cum_wdil_div ha,cum_rechart_right hgU hgr hw (div_pos hr ha)]
    have hc' := hv.2.2 r (show r ∈ q.side.ray by rw [hs]; change 0 < 1*r; linarith)
    rw [hs,abs_of_pos hr,Pocket.read,hs,pocket_atReal_dilated ha he] at hc'
    exact hc'.symm
  have hl (s : Side) (r : ℝ) (hr : 0 ≤ r) : (N61_1.wdil a W).cum s r = v.cum s r := by
    cases s
    · rw [cum_wdil_div ha,cum_left_nil]
      simpa only [hs,Side.opp] using (hv.2.1 r hr).symm
    · rcases hr.lt_or_eq with h | rfl
      · exact hpos h
      · exact cum_zero_of_pos (fun r hr => hpos hr)
  rw [heq,chordal_eq_of_cum hk (N61_1.ordered_wdil ha hW) hv.1 hl]

/-- The left shore law has the same exact charted-word description. -/
theorem left_shoreLaw_of_read {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {c : Curve} (hc : N4_5I.Good c) (hav : Disjoint c.realTrace Side.left.ray)
    {q : Pocket} (hq : q.ofChord c) (hs : q.side = .left) {a : ℝ} (ha : 0 < a)
    (he : EqOn (betweenChart (alongRay .left) c) (q.chart ∘ dilation a) (closure half))
    {v : Word} (hv : q.readsWord w v 0) :
    shoreLaw k w (alongRay .left) c true false = inChart q.chart (chordal k v) := by
  obtain ⟨U,hgU,hgl⟩ := betweenChart_strip hc hav
  let g := betweenChart (alongRay .left) c
  let W : Word := ⟨w.rechart g .left,[]⟩
  have hW : W.ordered := ordered_rechart hgU hgl hw
  have heq : shoreLaw k w (alongRay .left) c true false = inChart q.chart (chordal k (N61_1.wdil a W)) :=
    inChart_dilated_word hk hW ha hq.2.2.2.2.1.1.1.2 he
  have hpos {r : ℝ} (hr : 0 < r) : (N61_1.wdil a W).cum .left r = v.cum .left r := by
    rw [cum_wdil_div ha,cum_rechart_left hgU hgl hw (div_pos hr ha)]
    have hc' := hv.2.2 (-r) (show -r ∈ q.side.ray by rw [hs]; change 0 < -1*(-r); linarith)
    rw [hs,abs_neg,abs_of_pos hr,Pocket.read,hs,pocket_atReal_dilated ha he,neg_div] at hc'
    exact hc'.symm
  have hl (s : Side) (r : ℝ) (hr : 0 ≤ r) : (N61_1.wdil a W).cum s r = v.cum s r := by
    cases s
    · rcases hr.lt_or_eq with h | rfl
      · exact hpos h
      · exact cum_zero_of_pos (fun r hr => hpos hr)
    · rw [cum_wdil_div ha,cum_right_nil]
      simpa only [hs,Side.opp] using (hv.2.1 r hr).symm
  rw [heq,chordal_eq_of_cum hk (N61_1.ordered_wdil ha hW) hv.1 hl]

end IGBlueprint.Lib.N14_1
