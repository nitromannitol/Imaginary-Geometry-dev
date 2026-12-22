import IGBlueprint.Lib.N42_1MappedGeometry
import IGBlueprint.Lib.N42_1LiveChart
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N6_4Sup
import IGBlueprint.Lib.N4_1Transfer

/-! A genuine new local piece maps injectively through the actual old
chart whenever every point except its root is fresh. A zero-duration
piece is handled as a pause, including a pause at a nonzero real tip. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

open Set Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1FreshJoin

open N42_1JoinGeometry N42_1MappedGeometry N42_1LiveChart N42_1RayProfile

/-- Endpoints of a map through a chart continuous on the closed half
plane, including constant curves. -/
theorem mapped_ends {a : Curve} {F : SphereMap} (htr : a.trace⊆closure half)
    (hF : ContinuousOn F (closure half)) :
    (a.map F).start=F a.start ∧ (a.map F).finish=F a.finish := by
  rw [N17_2Chart.map_eq isClosed_closure.isCompact htr hF]
  constructor
  · rw [N4_3Rep.start_ofRaw,N17_2Chart.comp_apply]
    exact congrArg F (N1_2.run_eq_rep a 0).symm
  · rw [N4_3Rep.finish_ofRaw,N17_2Chart.comp_apply]
    exact congrArg F (N1_2.run_eq_rep a 1).symm

/-- The literal accumulated curve retains its initial endpoint, has the
mapped local endpoint, and has all required physical geometry. -/
theorem fresh_join {c : Cursor} (hc : LiveChart c) (hp : N42_1RayProfile.Profile c)
    (hStart : c.past.start=realPt 0) (hOld : c.past.trace⊆closure half)
    (hSimple : c.past.Nontrivial→c.past.Simple) (hRecord : Outward.recordsOnly c.past)
    {a : Curve} (hat : a.trace⊆closure half) (ha0 : a.start=realPt 0)
    (ha : a.Nontrivial→a.Simple) (hr : Outward.recordsOnly a)
    (hfresh : ∀ z∈a.trace,z≠realPt 0 → c.chart z∉c.past.trace) :
    let p := c.past.join (a.map c.chart)
    p.start=realPt 0 ∧ p.finish=c.chart a.finish ∧ p.trace=c.past.trace∪c.chart '' a.trace ∧
      p.trace⊆closure half ∧ (p.Nontrivial→p.Simple) ∧ Outward.recordsOnly p := by
  intro p
  let d := a.map c.chart
  have hends := mapped_ends hat hc.continuous
  have hj : c.past.finish=d.start := by rw [hends.1,ha0,hc.tip]
  have htrace : d.trace=c.chart '' a.trace := N19_2.trace_map_eq hat hc.continuous
  have ht : p.trace=c.past.trace∪c.chart '' a.trace := (trace_join hj).trans (by rw [htrace])
  refine ⟨(N31_6.start_join hj).trans hStart,(N31_6.finish_join hj).trans hends.2,ht,?_,?_⟩
  · rw [ht]
    exact union_subset hOld (image_subset_iff.2 (hc.closed.mono_left hat))
  by_cases hnt : a.Nontrivial
  · have hsub : a.trace⊆{z | z∈closure half ∧ (z=realPt 0 ∨ c.chart z∉c.past.trace)} :=
      fun z hz => ⟨hat hz,or_iff_not_imp_left.2 (hfresh z hz)⟩
    have hInj : InjOn c.chart a.trace := (injOn_free_root hc hp).mono hsub
    have hd := N6_4.map_simple_ends (N4_1.isCompact_trace a) Subset.rfl (hc.continuous.mono hat)
      hInj (ha hnt)
    apply records_join hSimple (fun _=>hd.1) hRecord
      (mapped_records hp hc.infinity (ha hnt) hat ha0 hc.continuous hInj hfresh hr) hj
    · intro z hz
      obtain ⟨v,hv,rfl⟩ := htrace ▸ hz.2
      by_cases hv0 : v=realPt 0
      · rw [hv0,hc.tip]
      · exact False.elim (hfresh v hv hv0 hz.1)
    · intro s x y hx hy hxOld hyNew hxy
      obtain ⟨v,hv,hvY⟩ := htrace ▸ hyNew
      by_cases hv0 : v=realPt 0
      · have hyEnd : c.past.finish=realPt y := by rw [hv0,hc.tip] at hvY; exact hvY
        obtain ⟨t,ht,hxt⟩ := hxOld
        have hlt : t<1 := lt_of_le_of_ne ht.2 (fun he => hxy (N61_1.realPt_injective (by rw [he,←Curve.finish,hyEnd] at hxt;exact hxt.symm)))
        exact hRecord s t ht 1 unitInterval.one_mem hlt x hx y hy hxt hyEnd
      · exact new_real_beyond hp hc.infinity (hat hv) hv0 (hfresh v hv hv0) hx hy hxOld hvY
  · have hd : ¬d.Nontrivial := by
      rw [Curve.Nontrivial,htrace]
      exact Set.not_nontrivial_iff.2 ((Set.not_nontrivial_iff.1 hnt).image _)
    change ((c.past.join d).Nontrivial → (c.past.join d).Simple) ∧ Outward.recordsOnly (c.past.join d)
    rw [join_trivial_right hj hd]
    exact ⟨hSimple,hRecord⟩

end IGBlueprint.Lib.N42_1FreshJoin

