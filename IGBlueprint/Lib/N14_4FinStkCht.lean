import IGBlueprint.Lib.N14_4FinStkOrd
import IGBlueprint.Lib.N14_4FinPrLaw
import IGBlueprint.Lib.N6_6Region

/-!
# Node 14.4, step 5: the pocket chart of a line and the law between two lines

`btw_pocket`: the chart of the right pocket of `c` is a chart between `c` and the right wall. `law_between`: the law of a line between `c`
and `b` is the image, by this chart, of the law of a line between the left wall and `b` read in the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4FinStk
open IGBlueprint IGBlueprint.Lib.N14_4 IGBlueprint.Lib.N14_4FinPr IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.N9_3Fin IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem)

variable {k : ℝ} {c b y : Curve} {f : SphereMap}

theorem btw_pocket (hc : N4_5I.Good c) (hav : Disjoint c.realTrace Side.right.ray) {q : Pocket} (hq : q.ofChord c) (hs : q.side = .right) :
    Btw c (alongRay .right) q.chart := by
  have hB := N14_1.isBetween_pocket_right hc hav hq hs
  have h1 := hB.1
  have e0 : c.start = pt 0 := hc.2.1
  have e1 : c.finish = pole := hc.2.2.1
  rw [e0, e1] at h1
  have hU : onSphere q.dom ⊆ half := (N6_6Region.dom_in hq).trans sdiff_subset
  have hup : MapsTo q.chart half half := fun p hp => hU (h1.1.1.1.2.2.1.mapsTo hp)
  refine ⟨⟨h1.1.1.2, h1.2, h1.1.2.2, hup, fun z hz => ?_⟩, h1.1.2.1, hB.2.2.2.1, hB.2.2.2.2⟩
  refine (h1.1.1.1.2.2.2.2 z (N17_2Chart.mem_half.2 hz) fun e => ?_).differentiableWithinAt
  obtain ⟨w, -, hw⟩ := hup (N17_2Chart.mem_half.2 hz)
  rw [e] at hw
  exact OnePoint.coe_ne_infty w hw

/-- The chart takes curves of the closed half-plane to curves, and back. -/
theorem put_meas (hf : Emb f) : Measurable (mapOnTrace (closure half) f) := measurable_mapOnTrace isCompact_K hf.cont
theorem rd_meas (hf : Emb f) : Measurable (N14_4FinPr.rd f) :=
  measurable_mapOnTrace (isCompact_K.image_of_continuousOn hf.cont) (N14_1.continuousOn_inverseOn isCompact_K hf.cont hf.inj)

theorem rd_put (hf : Emb f) (h0 : f (pt 0) = pt 0) (hy : y.trace ⊆ closure half) : N14_4FinPr.rd f (mapOnTrace (closure half) f y) = y :=
  (mapOnTrace_inverse (hf.strip h0)).1 y hy

/-- **The law between two lines, through the pocket.** -/
theorem law_between (hk : 0 < k) (B : Btw c (alongRay .right) f) (h : OrderedPair c b) (hy : Rgt y) (hb : y.map f = b) (w : Word) :
    (shoreLaw k ⟨[], []⟩ (alongRay .left) y true false).map (mapOnTrace (closure half) f) = shoreLaw k w c b false false := by
  have L := btw_left hy
  have hyt : y.trace ⊆ closure half := hy.chord.2.2
  have hs' : b.trace ⊆ f '' closure half := by
    rw [← hb]
    exact N17_2Comp.trace_map_subset isCompact_K hyt B.emb.cont (mapsTo_image _ _) (isCompact_K.image_of_continuousOn B.emb.cont).isClosed
  have P : Pull f b (N14_4FinPr.rd f b) := pull_of B.emb B.zero h.1.2.1 h.1.2.2.2.1 hs'
  have ey : N14_4FinPr.rd f b = y := by rw [← hb, ← mapOnTrace_apply hyt]; exact rd_put B.emb B.zero hyt
  rw [ey] at P
  have hc : Btw c b (f ∘ betweenChart (alongRay .left) y) := by
    refine ⟨B.emb.comp L.emb, (congrArg f L.zero).trans B.zero, ?_, ?_⟩
    · rw [bank, image_comp]
      exact (congrArg _ (L.left.trans (ray_open_trace .left))).trans B.left
    · rw [bank, image_comp]
      exact (congrArg _ L.right).trans P.opn
  obtain ⟨r, hr, he⟩ := N13_1Fin.btw_unique (N13_1Fin.btw_of_usable h.1) hc
  rw [← N17_2Chart.dilation_eq] at he
  have e1 : shoreLaw k w c b false false = inChart (f ∘ betweenChart (alongRay .left) y) (chordal k ⟨[], []⟩) :=
    N14_1.inChart_dilated_word (v := ⟨[], []⟩) hk nil_ordered hr (B.emb.comp L.emb).cont he
  rw [e1]
  show (inChart (betweenChart (alongRay .left) y) (chordal k ⟨[], []⟩)).map _ = _
  rw [inChart, inChart, AEMeasurable.map_map_of_aemeasurable (put_meas B.emb).aemeasurable (N14_1.aemeasurable_map_chordal hk nil_ordered L.emb.cont)]
  refine Measure.map_congr ?_
  filter_upwards [N3_2.ae_trace hk nil_ordered] with x hx
  have hs : (x.map (betweenChart (alongRay .left) y)).trace ⊆ closure half :=
    N17_2Comp.trace_map_subset isCompact_K hx L.emb.cont L.emb.maps isClosed_closure
  show mapOnTrace (closure half) f (x.map _) = _
  rw [mapOnTrace_apply hs]
  exact N17_2Chart.map_map isCompact_K isCompact_K hx L.emb.cont L.emb.maps B.emb.cont

end IGBlueprint.Lib.N14_4FinStk
