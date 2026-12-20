import IGBlueprint.Lib.N5_3PocketWordAssemble
import IGBlueprint.Lib.N5_3GeneralPaste
import IGBlueprint.Lib.N61_1F

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib N17_2Chart

theorem cum_dilation {a : ℝ} (ha : 0 < a) (w : Word) (s : Side) (r : ℝ) :
    (N61_1.wdil a w).cum s r = w.cum s (r/a) := by
  have e : (N61_1.wdil a w).atSide s = (w.atSide s).map (fun m => (a*m.1,m.2)) := by cases s <;> rfl
  rw [N14_1.cum_list',N14_1.cum_list',e,List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply,abs_mul,abs_of_pos ha]
  exact if_congr (by rw [le_div_iff₀ ha,mul_comm a]) rfl rfl

/-- Any two words representing the component data have the same nonnegative
cumulatives, including the root by right continuity. -/
theorem readsWord_cum_eq {p : Pocket} {w v u : Word} {b : ℝ}
    (hv : p.readsWord w v b) (hu : p.readsWord w u b) :
    ∀ s r, 0 ≤ r → v.cum s r = u.cum s r := by
  have hpos (r : ℝ) (hr : 0 < r) : v.cum p.side r = u.cum p.side r := by
    have hx : p.side.sign*r ∈ p.side.ray := by cases p.side <;> simp_all [Side.sign,Side.ray]
    have hr' : |p.side.sign*r| = r := by cases p.side <;> simp [Side.sign,abs_of_pos hr]
    simpa only [hr'] using (hv.2.2 _ hx).trans (hu.2.2 _ hx).symm
  intro s r hr
  by_cases hs : s = p.side
  · subst s
    rcases hr.lt_or_eq with h | rfl
    · exact hpos _ h
    · obtain ⟨r,⟨hv',hu'⟩,hr'⟩ := (((eventually_cum v p.side 0).and (eventually_cum u p.side 0)).and self_mem_nhdsWithin).exists
      exact hv'.symm.trans ((hpos r hr').trans hu')
  · have h : s = p.side.opp := by cases hs' : p.side <;> cases s <;> simp_all [Side.opp]
    rw [h,hv.2.1 r hr,hu.2.1 r hr]

/-- If two component charts differ by a positive dilation, the word in
the second coordinates is precisely the dilated first word. -/
theorem readsWord_dilation {p q : Pocket} {a : ℝ} (ha : 0 < a) (hs : p.side = q.side)
    (hchart : EqOn p.chart (q.chart ∘ dilation a) (closure half))
    {w v : Word} {b : ℝ} (hv : p.readsWord w v b) :
    q.readsWord w (N61_1.wdil a v) b := by
  refine ⟨N61_1.ordered_wdil ha hv.1,?_,?_⟩
  · intro r hr
    rw [cum_dilation ha,←hs,hv.2.1 _ (div_nonneg hr ha.le)]
  · intro x hx
    have hy : x/a ∈ p.side.ray := by
      rw [hs]
      change 0 < q.side.sign*(x/a)
      rw [←mul_div_assoc]
      exact div_pos hx ha
    have hreal : dilation a (realPt (x/a)) = realPt x := by
      change pt ((a : ℂ)*((x/a : ℝ) : ℂ)) = pt (x : ℂ)
      rw [←Complex.ofReal_mul,mul_div_cancel₀ _ ha.ne']
    have h := hchart (N9_8.realPt_mem_closure_half (x/a))
    rw [Function.comp_apply,hreal] at h
    have he : p.atReal (x/a) = q.atReal x := congrArg (fun z => (value z).re) h
    rw [cum_dilation ha,show |x|/a = |x/a| by rw [abs_div,abs_of_pos ha]]
    rw [←hs]
    exact (hv.2.2 _ hy).trans (by unfold Pocket.read; rw [he,hs])

theorem pocket_chart_law {k b : ℝ} (hk : 0 < k) {c : Curve}
    (hc : c.Simple ∧ halfChord c) {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord c)
    (hd : p.dom = q.dom) (hs : p.side = q.side) {w v u : Word}
    (hv : p.readsWord w v b) (hu : q.readsWord w u b) :
    inChart p.chart (chordal k v) = inChart q.chart (chordal k u) := by
  obtain ⟨hf,hl⟩ := times_of_dom hc hp hq hd
  have hsc := hp.2.2.2.2.1
  have htc := hq.2.2.2.2.1
  rw [←hd,←hf,←hl] at htc
  obtain ⟨a,ha,hfg⟩ := stripChart_unique
    (fun h => N17_2Comp.pole_not_mem_half (N6_6Region.dom_in hp h).1) hsc htc
  have hv' := readsWord_dilation ha hs hfg hv
  have hc' := N14_1.chordal_eq_of_cum hk hv'.1 hu.1 (readsWord_cum_eq hv' hu)
  have hdil := N61_1.chordal_wdil' hk hv.1 ha
  rw [←hc',hdil]
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hD : Continuous (dilation a) := by rw [dilation_eq]; exact continuous_aff ha 0
  have hDK : MapsTo (dilation a) (closure half) (closure half) := by rw [dilation_eq]; exact mapsTo_aff ha 0
  have hqC := hq.2.2.2.2.1.1.1.2
  rw [←show inChart (dilation a) (chordal k v) = (chordal k v).map _ from rfl,
    N17_2Comp.inChart_inChart (P := chordal k v) (N3_2.ae_trace hk hv.1) hqC hD.continuousOn hDK]
  unfold inChart
  exact Measure.map_congr ((N3_2.ae_trace hk hv.1).mono fun y hy => map_congr hy hfg)

end IGBlueprint.Lib.N5_3
