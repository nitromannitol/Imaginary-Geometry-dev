import IGBlueprint.Lib.N5_2FirstContactMeasure
import IGBlueprint.Lib.N4_5I

/-! A Borel test that a stopped directed helper curve covers a given
compact simple subarc, first meeting it at its initial endpoint at
positive duration and finishing the matched subarc before exit. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N27_5CoverEvent
open IGBlueprint CurveBorel
attribute [local instance] sphMetric sph_secondCountable CurveMeas.sph_borel

def entry (p : Curve×Curve) : ℝ := p.1.firstTime p.2.trace

def leave (p : Curve×Curve) : ℝ := p.1.firstTime {p.2.finish}

def middle (p : Curve×Curve) : Curve := p.1.part (entry p) (leave p)

def Covers (p : Curve×Curve) : Prop :=
  p.2.Simple ∧ 0<entry p ∧ entry p<leave p ∧ leave p<1 ∧ middle p=p.2

theorem measurable_entry : Measurable entry := N5_2.measurable_pair_firstTime

theorem measurable_leave : Measurable leave :=
  N5_3.measurable_firstTime_point.comp (measurable_fst.prodMk ((N1_1.measurable_run 1).comp measurable_snd))

theorem measurable_middle : Measurable middle :=
  CurveMeas.measurable_part.comp (measurable_fst.prodMk (measurable_entry.prodMk measurable_leave))

theorem measurableSet_covers : MeasurableSet {p : Curve×Curve | Covers p} := by
  exact (measurable_snd N4_5I.measurableSet_simple).inter
    ((measurableSet_lt measurable_const measurable_entry).inter
      ((measurableSet_lt measurable_entry measurable_leave).inter
        ((measurableSet_lt measurable_leave measurable_const).inter
          (measurableSet_eq_fun measurable_middle measurable_snd))))

/-- The first intersection is the specified incoming endpoint, the
terminal endpoint of the match is attained at a strictly later time,
and the entire preceding history avoids the matched subarc. -/
theorem covers_geometry {c J : Curve} (h : Covers (c,J)) :
    let a := entry (c,J)
    let b := leave (c,J)
    a∈unitInterval ∧ b∈unitInterval ∧ 0<a ∧ a<b ∧ b<1 ∧
    c.run a=J.start ∧ c.run b=J.finish ∧ c.part a b=J ∧
    Disjoint (c.run '' Ico 0 a) J.trace := by
  intro a b
  obtain ⟨hSimple,ha,hab,hb,hmid⟩ := h
  have hA : a∈unitInterval := N4_1.firstTime_mem c J.trace
  have hB : b∈unitInterval := N4_1.firstTime_mem c {J.finish}
  change c.part a b=J at hmid
  refine ⟨hA,hB,ha,hab,hb,?_,?_,hmid,?_⟩
  · rw [←N1_1J.part_start c a b,hmid]
  · rw [←N1_1J.part_finish c a b,hmid]
  · refine disjoint_left.2 ?_
    rintro _ ⟨t,ht,rfl⟩ hJ
    have htI : t∈unitInterval := ⟨ht.1,ht.2.le.trans hA.2⟩
    exact (not_le_of_gt ht.2) (N4_1.firstTime_le htI hJ)

end IGBlueprint.Lib.N27_5CoverEvent

#print axioms IGBlueprint.Lib.N27_5CoverEvent.measurableSet_covers
#print axioms IGBlueprint.Lib.N27_5CoverEvent.covers_geometry
