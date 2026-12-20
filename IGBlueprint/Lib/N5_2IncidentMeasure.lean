import IGBlueprint.Lib.N5_3ChartAt
import IGBlueprint.Lib.N5_3RecordRead
import IGBlueprint.Lib.N5_3RandomPocketWord

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
local instance : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace

/-- The existence of a normalized chart witness is Borel even for a
finite holder: chart uniqueness makes the raw-curve projection injective. -/
theorem measurable_incident_witness {s : Side} {x : ℝ} {D : Set ChartData}
    (hD : MeasurableSet D) (hsub : D⊆chartDataAt s x) :
    MeasurableSet {c : Curve | ∃ f : BankMap,∃ g : UpperMap,(c.rep,f,g)∈D} := by
  have hi : InjOn (Prod.fst : ChartData → RawCurve) (chartDataAt s x) := by
    intro p hp q hq he
    have hp' := datum_fit_at hp
    have hq' := datum_fit_at hq
    rw [←he] at hq'
    have hf : p.2.1=q.2.1 := ContinuousMap.ext fun z => (fill_at _ z.2).symm.trans
      ((hp'.unique hq' z.2).trans (fill_at _ z.2))
    have hg : p.2.2=q.2.2 := ContinuousMap.ext fun z => OnePoint.coe_injective (by
      change pt (p.2.2 z)=pt (q.2.2 z)
      rw [←hp.2.2.1 z,←hq.2.2.1 z,hf])
    exact Prod.ext he (Prod.ext hf hg)
  have hS := hD.image_of_measurable_injOn measurable_fst (hi.mono hsub)
  have he : {c : Curve | ∃ f : BankMap,∃ g : UpperMap,(c.rep,f,g)∈D} =
      Curve.rep ⁻¹' ((Prod.fst : ChartData → RawCurve) '' D) := by
    ext c
    constructor
    · rintro ⟨f,g,h⟩
      exact ⟨(c.rep,f,g),h,rfl⟩
    · rintro ⟨⟨r,f,g⟩,h,he⟩
      change r=c.rep at he
      subst r
      exact ⟨f,g,h⟩
  rw [he]
  exact CurveRepMeasurable.measurable_rep hS

/-- The measurable endpoints of the incident chart agree with the
endpoints of every physically incident, normalized pocket. -/
def incidentClock (s : Side) (x : ℝ) (c : Curve) : ℝ×ℝ :=
  (c.firstTime {wallChartAt s x c (wallPt 0)},c.firstTime {wallChartAt s x c ⟨pole,N17_2Chart.pole_mem⟩})

theorem measurable_incidentClock (s : Side) (x : ℝ) : Measurable (incidentClock s x) := by
  have h (z : BankDomain) : Measurable fun c : Curve=>c.firstTime {wallChartAt s x c z} := by
    have hm : Measurable (fun c : Curve=>wallChartAt s x c z) :=
      (ContinuousMap.measurable_eval z).comp (measurable_wallChartAt s x)
    have hpair : Measurable (fun c : Curve=>(c,wallChartAt s x c z)) := measurable_id.prodMk hm
    let g : Curve × Sph → ℝ := fun p=>p.1.firstTime {p.2}
    have hg : Measurable g := N5_3.measurable_firstTime_point
    change Measurable (g ∘ (fun c : Curve=>(c,wallChartAt s x c z)))
    exact hg.comp hpair
  exact (h (wallPt 0)).prodMk (h ⟨pole,N17_2Chart.pole_mem⟩)

theorem incidentClock_eq {c : Curve} (hc : c.Simple) {p : Pocket} {s : Side} {x : ℝ}
    (hx : x∈s.ray) (hp : N9_8.ispec c x p) : incidentClock s x c=(p.first,p.last) := by
  have hchart := wallChartAt_spec hx hp
  have h0 : wallChartAt s x c (wallPt 0)=c.run p.first := by
    rw [←fill_at _ (wallPt 0).2,hchart (wallPt 0).2]
    exact hp.1.2.2.2.2.1.1.2.1
  have h1 : wallChartAt s x c ⟨pole,N17_2Chart.pole_mem⟩=c.run p.last := by
    rw [←fill_at _ N17_2Chart.pole_mem,hchart N17_2Chart.pole_mem]
    exact hp.1.2.2.2.2.1.1.2.2
  have hi (t : ℝ) (ht : t∈unitInterval) : c.firstTime {c.run t}=t := by
    obtain ⟨hu,he⟩ := N17_2Step.firstTime_spec (N9_8.run_mem_trace c t)
    exact hc hu ht he
  unfold incidentClock
  rw [h0,h1,hi _ ⟨hp.1.1,hp.1.2.1.le.trans hp.1.2.2.1⟩,hi _ ⟨hp.1.1.trans hp.1.2.1.le,hp.1.2.2.1⟩]

end IGBlueprint.Lib.N5_2
