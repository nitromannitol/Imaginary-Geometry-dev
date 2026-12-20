import IGBlueprint.Lib.N5_3CellLabels

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N6_6Region

theorem passive_cells_distinct {c y : Curve} {side : Side} (hcy : Pasted c y side)
    {p r : Pocket} (hp : p.ofChord c) (hs : p.side ≠ side)
    (hr : r.ofChord y) (hrs : r.side ≠ side.opp) :
    onSphere p.dom ≠ onSphere r.dom := by
  intro he
  obtain ⟨x,hx,hm⟩ := untouched_real_exists hcy hp hs
  have hP := untouched_real_classification hp hx hm
  have hR := untouched_real_classification hr (he ▸ hx) (by rwa [union_comm])
  have hside := N6_6.side_eq_of_sign (N9_8.mem_physicalRay.1 (hp.2.2.2.2.2.1 hP))
    (N9_8.mem_physicalRay.1 (hr.2.2.2.2.2.1 hR))
  cases side <;> cases hp' : p.side <;> cases hr' : r.side <;> simp_all [Side.opp]

theorem passive_active_genuine {c y : Curve} {side : Side}
    (hcy : Pasted c y side) (hyc : Pasted y c side.opp)
    {p r v : Pocket} (hp : p.ofChord c) (hs : p.side ≠ side)
    (hr : r.ofChord y) (hrs : r.side = side.opp) (hv : v.ofChord (r.branch c))
    (he : onSphere p.dom = r.chart '' onSphere v.dom) : v.side = r.side := by
  obtain ⟨x,hx,hm⟩ := untouched_real_exists hcy hp hs
  exact (subdivided_real_classification hyc hr hrs hv (he ▸ hx) (by rwa [union_comm])).1

theorem matched_active_gap {c y : Curve} {side : Side}
    (hc : c.Simple) (hy : y.Simple) (hcy : Pasted c y side) (hyc : Pasted y c side.opp)
    {p q r v : Pocket} (hp : p.ofChord c) (hs : p.side = side)
    (hq : q.ofChord (p.branch y)) (hr : r.ofChord y) (hrs : r.side = side.opp)
    (hv : v.ofChord (r.branch c))
    (he : p.chart '' onSphere q.dom = r.chart '' onSphere v.dom) :
    q.side = p.side.opp ∧ v.side = r.side.opp := by
  have hne : q.side ≠ p.side := by
    intro hq'
    obtain ⟨x,hx,hmiss⟩ := subdivided_real_exists hc hcy hp hs hq hq'
    obtain ⟨hv',u,hu,he'⟩ := subdivided_real_classification hyc hr hrs hv (he ▸ hx) (by rwa [union_comm])
    obtain ⟨_,z,hz,hz'⟩ := subdivided_real_classification hcy hp hs hq hx hmiss
    have hP : realPt x ∈ p.base := by
      rw [←hz']
      exact N6_6Compose.composite_base hq hq' hz
    have hR : realPt x ∈ r.base := he' ▸ N6_6Compose.composite_base hv hv' hu
    have hside := N6_6.side_eq_of_sign (N9_8.mem_physicalRay.1 (hp.2.2.2.2.2.1 hP))
      (N9_8.mem_physicalRay.1 (hr.2.2.2.2.2.1 hR))
    cases side <;> simp_all [Side.opp]
  have hne' : v.side ≠ r.side := by
    intro hv'
    obtain ⟨x,hx,hmiss⟩ := subdivided_real_exists hy hyc hr hrs hv hv'
    exact hne (subdivided_real_classification hcy hp hs hq (he.symm ▸ hx) (by rwa [union_comm])).1
  constructor
  · cases hp' : p.side <;> cases hq' : q.side <;> simp [hp',hq',Side.opp] at hne ⊢
  · cases hr' : r.side <;> cases hv' : v.side <;> simp [hr',hv',Side.opp] at hne' ⊢

end IGBlueprint.Lib.N5_3
