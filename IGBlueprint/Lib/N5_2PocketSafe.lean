import IGBlueprint.Lib.N6_6Region
import IGBlueprint.Lib.N5_2L

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N6_6Region IGBlueprint.Lib.N5_2L

/-- A pocket together with its genuine open base is relatively open in
the physical closed half-plane. The path-facing bank stays outside. -/
theorem pocket_safe_nhds {p : Pocket} {c : Curve} (hp : p.ofChord c) {z : Sph}
    (hz : z∈onSphere p.dom∪p.base) :
    ∃ V : Set Sph,IsOpen V ∧ z∈V ∧ V∩closure half⊆onSphere p.dom∪p.base := by
  rcases hz with hz|hz
  · exact ⟨onSphere p.dom,(dom_region hp).1,hz,fun _ h=>Or.inl h.1⟩
  obtain ⟨x,_,he⟩ := hp.2.2.2.2.2.1 hz
  subst z
  have hmiss : realPt x∉c.trace := disjoint_left.1 hp.2.2.2.2.2.2.1 hz
  obtain ⟨V,hVo,hxV,hV⟩ := half_near (dom_region hp).1 (dom_closed hp) hmiss (base_closure hp hz)
    ((dom_in hp).trans sdiff_subset)
  obtain ⟨ε,hε,hbase⟩ := Metric.mem_nhds_iff.1 (N6_6.base_nhds hp hz)
  let Q := pt '' Metric.ball (x:ℂ) ε
  have hQo : IsOpen Q := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  refine ⟨V∩Q,hVo.inter hQo,⟨hxV,⟨x,Metric.mem_ball_self hε,rfl⟩⟩,?_⟩
  intro w hw
  by_cases hwH : w∈half
  · exact Or.inl (hV ⟨hw.1.1,hwH⟩)
  · obtain ⟨a,ha,rfl⟩ := hw.1.2
    obtain ⟨u,hu⟩ := N4_5B.frontier_real ⟨hw.2,hwH⟩ (OnePoint.coe_ne_infty a)
    have he : a=(u:ℂ) := OnePoint.coe_injective hu
    subst a
    right
    apply hbase
    change dist u x<ε
    rw [Metric.mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real] at ha
    simpa only [Real.dist_eq,Real.norm_eq_abs] using ha

/-- The physically translated safe set is open on the fixed closed
half-plane used to select the countable family of caps. -/
theorem translated_safe_open {p : Pocket} {c : Curve} (hp : p.ofChord c) (y : ℝ) :
    IsOpen {z : closure half | translate (y:ℂ) z.val∈onSphere p.dom∪p.base} := by
  apply isOpen_iff_mem_nhds.2
  intro z hz
  obtain ⟨V,hV,hz',hsub⟩ := pocket_safe_nhds hp hz
  have hT : Continuous fun z : closure half=>translate (y:ℂ) z.val := (N5_2.continuous_translate _).comp continuous_subtype_val
  refine Filter.mem_of_superset ((hV.preimage hT).mem_nhds hz') ?_
  intro w hw
  exact hsub ⟨hw,translate_closure (by simp) w.property⟩

end IGBlueprint.Lib.N5_2
