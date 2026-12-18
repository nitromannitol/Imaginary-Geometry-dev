import IGBlueprint.Lib.N3_2Pasted
import IGBlueprint.Lib.N3_2FreeLaw

/-! The measures on physical component paths are independent of which
representative chart is chosen. Only the readout depends on the chart. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical
namespace IGBlueprint.Lib.N3_2
open YuWays

def diskLaw {c : Curve} (k a b : ℝ) (i : Disks c) :=
  inChart (representative i).chart (adjLaw k a b)

def pullArc (p : Pocket) (z : Curve) := z.map (InverseOn p.chart (closure half))

variable {k a b : ℝ} {c : Curve} {p : Pocket}

theorem ae_input {k a b : ℝ} (hk : 0 < k) (hp : p.ofChord c) :
    AEMeasurable (fun y : Curve => y.map p.chart) (adjLaw k a b) :=
  N17_2Chart.aemeasurable_map isClosed_closure.isCompact hp.2.2.2.2.1.1.1.2
    (ae_trace hk (ordered_adj _ _))

theorem prob_disk (hk : 0 < k) (i : Disks c) : IsProbabilityMeasure (diskLaw k a b i) := by
  haveI : IsProbabilityMeasure (adjLaw k a b) :=
    StageLaw.isProbabilityMeasure_chordal hk (ordered_adj _ _)
  exact (Measure.isProbabilityMeasure_map_iff (ae_input hk (rep_info i).1)).2 inferInstance

theorem ae_piece (hk : ordinary k) (ha : -2 < a) (hb : -2 < b) (i : Disks c) :
    ∀ᵐ z ∂diskLaw k a b i, Piece c i z := by
  haveI : IsProbabilityMeasure (adjLaw k a b) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  obtain ⟨hp,_,hd⟩ := rep_info i
  have h := ae_input (a := a) (b := b) hk.1 hp
  rw [diskLaw,inChart,Measure.map_congr h.ae_eq_mk]
  apply AeFactor.ae_map_of_ae h.measurable_mk
  filter_upwards [h.ae_eq_mk,good_adjacent hk ha hb] with y he hy
  rw [← he]
  obtain ⟨hs,he₀,he₁,ht⟩ := in_disk hp hy.1 hy.2
  rw [hd] at ht
  exact ⟨hs,he₀.trans hp.2.2.2.2.1.1.2.1,he₁.trans hp.2.2.2.2.1.1.2.2,ht⟩

theorem pullArc_law (hc : Free c) (hk : ordinary k) (ha : -2 < a) (hb : -2 < b)
    (hp : p.ofChord c) (hs : p.side = .left) :
    HasLawOn (diskLaw k a b (diskOf hp hs)) (pullArc p) (adjLaw k a b) := by
  haveI : IsProbabilityMeasure (adjLaw k a b) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  obtain ⟨hq,_,hd⟩ := rep_info (diskOf hp hs)
  obtain ⟨hf,hl⟩ := times_of_dom hc hq hp hd
  have hm := ae_input (a := a) (b := b) hk.1 hp
  have he : ∀ᵐ y ∂adjLaw k a b, id y = pullArc p (hm.mk _ y) := by
    filter_upwards [hm.ae_eq_mk,good_adjacent hk ha hb] with y h hy
    rw [← h]
    exact (undo_chart hp hy.2).symm
  have h := AeFactor.aemeasurable_of_factor hm.measurable_mk measurable_id he
  rw [diskLaw,chart_law_of_ends hk.1 hq hp hd hf hl,inChart,Measure.map_congr hm.ae_eq_mk]
  refine ⟨h,?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable h hm.measurable_mk.aemeasurable]
  exact (Measure.map_congr (g := id) (Filter.EventuallyEq.symm he)).trans Measure.map_id

end IGBlueprint.Lib.N3_2
