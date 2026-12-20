import IGBlueprint.Lib.N5_2BaseMeasure
import IGBlueprint.Lib.N5_3PairCellGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

/-- The real base is recovered from the physical component and the
holder, independently of chart normalization. -/
theorem base_eq_of_region {c : Curve} {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord c)
    (hd : onSphere p.dom=onSphere q.dom) : p.base=q.base := by
  have hsub {a b : Pocket} (ha : a.ofChord c) (hb : b.ofChord c)
      (he : onSphere a.dom=onSphere b.dom) : a.base⊆b.base := by
    intro z hz
    have hcl := N6_6Region.base_closure ha hz
    rw [he] at hcl
    rcases N6_6Region.closed_cases hb hcl with h|h|⟨r,hr,he'⟩
    · obtain ⟨x,_,rfl⟩ := ha.2.2.2.2.2.1 hz
      exact ((N4_5B.realPt_mem_frontier x).2 (N6_6Region.dom_in hb h).1).elim
    · exact h
    · exact (disjoint_left.1 ha.2.2.2.2.2.2.1 hz (he' ▸ N9_8.run_mem_trace c r)).elim
  exact Subset.antisymm (hsub hp hq hd) (hsub hq hp hd.symm)

/-- Every actual incident pocket is represented by the measured chart,
with the same side, real base, entry and closing clocks. -/
theorem incident_read_of_pocket {c : Curve} (hc : c.Simple) {p : Pocket} (hp : p.ofChord c)
    {y : ℝ} (hy : realPt y∈p.base) :
    incidentAvailable p.side y c ∧
      bank (fillChart (wallChartAt p.side y c)) p.side=p.base ∧
      (incidentClock p.side y c).1=p.first ∧ (incidentClock p.side y c).2=p.last ∧
      wallChartAt p.side y c ⟨pole,N17_2Chart.pole_mem⟩=p.exit := by
  have hy' := hy
  obtain ⟨_,⟨t,ht,rfl⟩,he⟩ := hy'
  obtain ⟨q,hq⟩ := N6_6Pocket.ispec_of_chart hp ht he
  have hmiss : realPt y∉c.trace := disjoint_left.1 hp.2.2.2.2.2.2.1 hy
  have hd := N6_6Region.region_at (N6_6Region.dom_region hp) (N6_6Region.dom_region hq.1)
    (N6_6Region.dom_in hp) (N6_6Region.dom_in hq.1) (N6_6Region.dom_closed hp)
    (N6_6Region.dom_closed hq.1) hmiss (N6_6Region.base_closure hp hy)
    (N6_6Region.base_closure hq.1 hq.2.1)
  have hside : p.side=q.side := side_eq_of_pocket_region hp hq.1 hd
  have hyr : y∈p.side.ray := N9_8.mem_physicalRay.1 (hp.2.2.2.2.2.1 hy)
  have hends := N6_6Region.same_ends hp hq.1 hc hd
  have hf : p.first=q.first := hc ⟨hp.1,hp.2.1.le.trans hp.2.2.1⟩
    ⟨hq.1.1,hq.1.2.1.le.trans hq.1.2.2.1⟩
    (hp.2.2.2.2.1.1.2.1.symm.trans (hends.1.trans hq.1.2.2.2.2.1.1.2.1))
  have hl : p.last=q.last := hc ⟨hp.1.trans hp.2.1.le,hp.2.2.1⟩
    ⟨hq.1.1.trans hq.1.2.1.le,hq.1.2.2.1⟩
    (hp.2.2.2.2.1.1.2.2.symm.trans (hends.2.trans hq.1.2.2.2.2.1.1.2.2))
  have hclock := incidentClock_eq hc hyr hq
  have hchart := wallChartAt_spec hyr hq
  have hb : bank (fillChart (wallChartAt p.side y c)) p.side=q.base := by
    unfold Pocket.base
    rw [←hside]
    unfold bank
    apply image_congr
    rintro z ⟨r,hr,rfl⟩
    exact hchart (N9_8.realPt_mem_closure_half r)
  refine ⟨incidentAvailable_of_ispec hc hyr hq,hb.trans (base_eq_of_region hp hq.1 hd).symm,?_,?_,?_⟩
  · rw [hclock,←hf]
  · rw [hclock,←hl]
  · rw [←fill_at _ N17_2Chart.pole_mem,hchart N17_2Chart.pole_mem]
    exact hends.2.symm

end IGBlueprint.Lib.N5_2
