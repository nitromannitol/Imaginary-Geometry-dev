import IGBlueprint.Lib.N3_2Free
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N5_2S

/-! The independent input law in the single component. Mapping it to the
physical disk produces the holder law for every choice of its chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace IGBlueprint.Lib.N3_2
open IGBlueprint YuWays

variable {C : Curve} {p q : Pocket} {s : Side}
  (ha : Disjoint C.realTrace s.ray) (hc : C.Simple) (hc' : halfChord C)
  (hp : p.ofChord C) (hs : p.side = s)

theorem undo_chart (hp : p.ofChord C) {Y : Curve} (hy' : halfChord Y) :
    (Y.map p.chart).map (InverseOn p.chart (closure half)) = Y := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hpc := hp.2.2.2.2.1.1.1.2
  have hKi := hK.image_of_continuousOn hpc
  have hi := N14_1.continuousOn_inverseOn hK hpc hp.2.2.2.2.1.2
  rw [N17_2Chart.map_map hK hKi hy'.2.2 hpc
    (mapsTo_image _ _) hi,N17_2Chart.map_congr (f := InverseOn p.chart (closure half) ∘ p.chart) (g := id) hy'.2.2
      (fun _ hx => N6_6Branch.inverse_at hp hx)]
  exact N1_1.map_id Y

theorem chart_law_of_ends {k a b : ℝ} (hk : 0 < k) (hp : p.ofChord C) (hq : q.ofChord C)
    (hd : p.dom = q.dom) (he : p.first = q.first) (hx : p.last = q.last) :
    inChart p.chart (adjLaw k a b) = inChart q.chart (adjLaw k a b) := by
  have hsc := hp.2.2.2.2.1
  have htc := hq.2.2.2.2.1
  rw [← hd,← he,← hx] at htc
  refine N17_2Chart.inChart_eq_of_stripChart ?_ (ae_trace hk (ordered_adj a b))
    (fun h => N17_2Comp.pole_not_mem_half (N6_6Region.dom_in hp h).1) hsc htc
  intro r hr
  have hw : N61_1.wdil r (Word.adjacent a b) = Word.adjacent a b := by
    simp [N61_1.wdil,Word.adjacent]
  have e := N61_1.chordal_wdil' hk (ordered_adj a b) hr
  rw [hw] at e
  exact e.symm

include ha hc hc' hp hs in
theorem free_branch_inverse {Y : Curve} (hy : Y.Simple) (hy' : halfChord Y) :
    p.branch (Y.map p.chart) = Y := by
  obtain ⟨hz,hz',_⟩ := map_free_chord ha hc hc' hp hs hy hy'
  unfold Pocket.branch
  rw [(free_between ha hc hc' hp hs hz hz').2,undo_chart hp hy']

include ha hc hc' hp hs in
theorem free_chart_law {k a b : ℝ} (hk : 0 < k) (hq : q.ofChord C) (ht : q.side = s) :
    inChart p.chart (adjLaw k a b) = inChart q.chart (adjLaw k a b) := by
  obtain ⟨hu,hv⟩ := N14_1.first_last hc hc'.1 hc'.2.1 hp (by rwa [hs])
  obtain ⟨hu',hv'⟩ := N14_1.first_last hc hc'.1 hc'.2.1 hq (by rwa [ht])
  exact chart_law_of_ends hk hp hq (free_domain ha hp hs hq ht)
    (hu.trans hu'.symm) (hv.trans hv'.symm)

theorem good_adjacent {k a b : ℝ} (hk : ordinary k) (ha : -2 < a) (hb : -2 < b) :
    ∀ᵐ c ∂adjLaw k a b, c.Simple ∧ halfChord c := by
  have hl : (Word.adjacent a b).legal := by
    refine ⟨ordered_adj a b,fun s r hr => ?_⟩
    rw [cum_adjacent_side _ _ _ hr]
    cases s
    · exact ha
    · exact hb
  have hr := N5_2.ready_of_legal hl
  exact (N4_5I.C3a k _ hk hr hl).mono fun _ h =>
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

include ha hc hc' hp hs in
theorem free_branch_law {k a b : ℝ} (hk : ordinary k) (ha' : -2 < a) (hb : -2 < b) :
    HasLawOn (inChart p.chart (adjLaw k a b)) p.branch (adjLaw k a b) := by
  haveI : IsProbabilityMeasure (adjLaw k a b) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  have hm : AEMeasurable (fun y : Curve => y.map p.chart) (adjLaw k a b) :=
    N17_2Chart.aemeasurable_map isClosed_closure.isCompact hp.2.2.2.2.1.1.1.2
      (ae_trace hk.1 (ordered_adj _ _))
  have he : ∀ᵐ y ∂adjLaw k a b, id y = p.branch (hm.mk _ y) := by
    filter_upwards [hm.ae_eq_mk,good_adjacent hk ha' hb] with y h hy
    rw [← h]
    exact (free_branch_inverse ha hc hc' hp hs hy.1 hy.2).symm
  have h := AeFactor.aemeasurable_of_factor hm.measurable_mk measurable_id he
  rw [inChart,Measure.map_congr hm.ae_eq_mk]
  refine ⟨h,?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable h hm.measurable_mk.aemeasurable,
    Measure.map_congr (f := p.branch ∘ hm.mk _ ) (g := id) (Filter.EventuallyEq.symm he),Measure.map_id]

include ha hc hc' hp hs in
theorem free_pasted_ae {k a b : ℝ} (hk : ordinary k) (ha' : -2 < a) (hb : -2 < b) :
    ∀ᵐ y ∂inChart p.chart (adjLaw k a b), Pasted C y s := by
  haveI : IsProbabilityMeasure (adjLaw k a b) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  have hm : AEMeasurable (fun y : Curve => y.map p.chart) (adjLaw k a b) :=
    N17_2Chart.aemeasurable_map isClosed_closure.isCompact hp.2.2.2.2.1.1.1.2
      (ae_trace hk.1 (ordered_adj _ _))
  rw [inChart,Measure.map_congr hm.ae_eq_mk]
  apply AeFactor.ae_map_of_ae hm.measurable_mk
  filter_upwards [hm.ae_eq_mk,good_adjacent hk ha' hb] with y h hy
  rw [← h]
  exact free_pasted ha hc hc' hp hs hy.1 hy.2

end IGBlueprint.Lib.N3_2
