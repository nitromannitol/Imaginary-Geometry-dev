import IGBlueprint.Lib.N5_2IncidentMeasure
import IGBlueprint.Lib.N5_2PocketFromFit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
local instance : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace

private def shoreOpen (s : Side) : Set Sph := pt '' {z : ℂ | 0<s.sign*z.re}

private theorem shoreOpen_open (s : Side) : IsOpen (shoreOpen s) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))

private def shoreData (s : Side) (x : ℝ) : Set ChartData :=
  chartDataAt s x ∩ {w | ∀ t : s.ray,w.2.1 (wallPt t)∈shoreOpen s}

private theorem shoreData_borel (s : Side) (x : ℝ) : MeasurableSet (shoreData s x) := by
  letI : LocallyCompactSpace s.ray := (ray_open s).locallyCompactSpace
  exact (chartDataAt_borel s x).inter (all_open ((shoreOpen_open s).preimage (by fun_prop)))

/-- The domain of the selected physical chart, with its bank on the
specified shore, is a measurable set of holders. -/
def incidentAvailable (s : Side) (x : ℝ) (c : Curve) : Prop :=
  (∃ f : BankMap,∃ g : UpperMap,(c.rep,f,g)∈shoreData s x) ∧
    (incidentClock s x c).1<(incidentClock s x c).2

theorem measurable_incidentAvailable (s : Side) (x : ℝ) : MeasurableSet {c : Curve | incidentAvailable s x c} := by
  have hClock := measurable_incidentClock s x
  exact (measurable_incident_witness (shoreData_borel s x) inter_subset_left).inter (measurableSet_lt hClock.fst hClock.snd)

/-- The measured chart with an ordered pair of endpoints has all the
frozen pocket data, including the calibrated argument. -/
theorem incidentAvailable_spec {c : Curve} (hc : c.Simple) {s : Side} {x : ℝ}
    (h : incidentAvailable s x c) :
    ∃ p : Pocket,p.ofChord c ∧ p.side=s ∧ p.chart=fillChart (wallChartAt s x c) ∧
      p.chart (realPt s.sign)=realPt x ∧ p.first=(incidentClock s x c).1 ∧ p.last=(incidentClock s x c).2 := by
  obtain ⟨⟨f,g,hfg⟩,horder⟩ := h
  have hfit := datum_fit_at hfg.1
  rw [N17_2Chart.ofRaw_rep] at hfit
  have hf := (select_data_at s x).choose_spec.2 (c.rep,f,g) hfg.1
  change f=wallChartAt s x (Curve.ofRaw c.rep) at hf
  rw [N17_2Chart.ofRaw_rep] at hf
  have hb : bank (fillChart f) s⊆s.physicalRay := by
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    have h := hfg.2 ⟨t,ht⟩
    have he := fill_at f (N9_8.realPt_mem_closure_half t)
    change f ⟨realPt t,N9_8.realPt_mem_closure_half t⟩∈shoreOpen s at h
    rw [←he] at h
    obtain ⟨z,hz,hze⟩ := h
    have hzH : pt z∈closure half := by
      rw [hze]
      exact (hfit.ext.2.image_closure (mem_image_of_mem _ (N9_8.realPt_mem_closure_half t))) |> fun h=>closure_mono (hfit.inside.trans sdiff_subset) h
    have hzbar := N1_1.mem_closure_half hzH
    have hnot := (hfit.shore t ht).1
    rw [←hze] at hnot
    have hz0 : z.im=0 := le_antisymm (not_lt.1 fun h=>hnot ⟨z,h,rfl⟩) hzbar
    refine ⟨z.re,hz,?_⟩
    have he' : (z.re:ℂ)=z := Complex.ext rfl (by simp [hz0])
    rw [realPt,he',hze]
  have hz0 : f (wallPt 0)=fillChart f (pt 0) := by
    rw [←fill_at f (wallPt 0).2]
    change fillChart f (realPt 0)=fillChart f (pt 0)
    simp [realPt]
  have hz1 : f ⟨pole,N17_2Chart.pole_mem⟩=fillChart f pole := (fill_at f N17_2Chart.pole_mem).symm
  have ho : c.firstTime {fillChart f (pt 0)}<c.firstTime {fillChart f pole} := by
    change c.firstTime {wallChartAt s x c (wallPt 0)}<c.firstTime {wallChartAt s x c ⟨pole,N17_2Chart.pole_mem⟩} at horder
    rw [←hf,hz0,hz1] at horder
    exact horder
  obtain ⟨p,hp,hs,hchart,hmark,hfirst,hlast⟩ := pocket_of_fit hc hfit hb ho
  refine ⟨p,hp,hs,hchart.trans (congrArg fillChart hf),hmark,?_,?_⟩
  · rw [hfirst,show (incidentClock s x c).1=c.firstTime {wallChartAt s x c (wallPt 0)} from rfl,←hf,hz0]
  · rw [hlast,show (incidentClock s x c).2=c.firstTime {wallChartAt s x c ⟨pole,N17_2Chart.pole_mem⟩} from rfl,←hf,hz1]

/-- An actual normalized pocket always supplies the measured witness. -/
theorem incidentAvailable_of_ispec {c : Curve} (hc : c.Simple) {s : Side} {x : ℝ} (hx : x∈s.ray)
    {p : Pocket} (hp : N9_8.ispec c x p) : incidentAvailable s x c := by
  have hs : p.side=s := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) hx
  let f := wallChartAt s x c
  have he := wallChartAt_spec hx hp
  obtain ⟨hd,_,_,_,_⟩ := N4_5J.pocket_facts hp.1
  let g : UpperMap := ⟨_,continuousOn_iff_continuous_restrict.1 hd.continuousOn⟩
  have hraw : range c.rep=c.trace := (N7_1C.trace_eq_range c).symm
  have hf (z : BankDomain) : f z=p.chart z.val := (fill_at _ z.2).symm.trans (he z.2)
  have hbase (t : s.ray) : f (wallPt t)∈p.base := by
    rw [hf]
    exact ⟨_,⟨t.val,hs.symm ▸ t.2,rfl⟩,rfl⟩
  have hi (z : H) : f (upperPt z)∈half\c.trace := by
    rw [hf]
    exact N6_6Region.dom_in hp.1 (hp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo (N6_6.pt_mem_half z.2))
  have hdata : (c.rep,f,g)∈chartDataAt s x := by
    refine ⟨fun a b h=>Subtype.ext (hp.1.2.2.2.2.1.2 a.2 b.2 (by simpa only [hf] using h)),
      hd.congr (fun z hz=>dif_pos hz),?_,fun z=>(hi z).1,?_,?_,?_,?_,?_,?_,?_⟩
    · intro z
      rw [hf]
      exact N17_2Chart.chart_pt (fun a=>N17_2Comp.pole_not_mem_half (N6_6Region.dom_in hp.1 a).1) hp.1.2.2.2.2.1 z.2
    · intro z; rw [hraw]; exact (hi z).2
    · intro t h; exact disjoint_left.1 (N6_6Compose.base_off hp.1) (hbase t) h
    · intro t; rw [hraw]; exact disjoint_left.1 hp.1.2.2.2.2.2.2.1 (hbase t)
    · intro t; rw [hf,hraw]
      apply N6_6Compose.opp_mem hp.1
      have h := t.2
      change 0<s.opp.sign*t.val at h
      rw [N6_6.opp_sign,neg_mul] at h
      rw [hs]
      exact neg_pos.1 h
    · rw [hf,hraw]
      change p.chart (realPt 0)∈c.trace
      rw [show realPt 0=pt 0 by simp [realPt],hp.1.2.2.2.2.1.1.2.1]
      exact N9_8.run_mem_trace _ _
    · rw [hf,hraw,hp.1.2.2.2.2.1.1.2.2]
      exact N9_8.run_mem_trace _ _
    · rw [hf,←hs]; exact hp.2.2.1
  have hshore : ∀ t : s.ray,f (wallPt t)∈shoreOpen s := by
    intro t
    obtain ⟨r,hr,he'⟩ := hp.1.2.2.2.2.2.1 (hbase t)
    refine ⟨(r:ℂ),?_,he'⟩
    change 0<s.sign*r
    rwa [←hs]
  refine ⟨⟨f,g,hdata,hshore⟩,?_⟩
  rw [incidentClock_eq hc hx hp]
  exact hp.1.2.1


end IGBlueprint.Lib.N5_2
