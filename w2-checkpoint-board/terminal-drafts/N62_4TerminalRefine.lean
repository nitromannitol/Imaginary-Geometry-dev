import IGBlueprint.Lib.N62_4TailEquality
import IGBlueprint.Lib.N62_4MergeEvent
import IGBlueprint.Lib.N15_1Same

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N62_4
open IGBlueprint.Lib.N15_1

/-- The measurable rational merger test supplies a nondegenerate common
terminal piece on the actual two curves. -/
theorem tail_of_mergeAt {c d : Curve} (hc : c.Simple) (hd : d.Simple) {q : ℚ}
    (hm : mergeAt q c d) :
    ∃ t∈Ioo (0:ℝ) 1,c.part q 1=d.part t 1 := by
  obtain ⟨hq,hfin,hn,he⟩ := hm
  let t := d.firstTime {c.run q}
  have ht : t∈Icc (0:ℝ) 1 := ⟨N2_9.firstTime_nonneg _ _,N2_9.firstTime_le_one _ _⟩
  have h1 : d.firstTime {pole}=1 := by
    rw [←hfin,show d.finish=d.run 1 from rfl,firstTime_run hd unitInterval.one_mem]
  change c.part q 1=d.part t (d.firstTime {pole}) at he
  rw [h1] at he
  have hstart := congrArg Curve.start he
  rw [N1_1J.part_start,N1_1J.part_start] at hstart
  have h0 : 0<t := by
    by_contra! h
    have hz : t=0 := le_antisymm h ht.1
    rw [hz] at hstart
    exact hn hstart
  have ht1 : t<1 := by
    refine lt_of_le_of_ne ht.2 ?_
    intro h
    have hfinish := congrArg Curve.finish he
    rw [N1_1J.part_finish,N1_1J.part_finish] at hfinish
    rw [h] at hstart
    exact hq.2.ne (hc (Ioo_subset_Icc_self hq) unitInterval.one_mem (hstart.trans hfinish.symm))
  exact ⟨t,⟨h0,ht1⟩,he⟩

/-- If two simple directed terminal pieces lie on one common simple
probe, some later nondegenerate tail lies in both pieces. -/
theorem exists_common_tail {p a b : Curve} (hp : p.Simple) (ha : a.Simple) (hb : b.Simple)
    (haT : a.trace⊆p.trace) (hbT : b.trace⊆p.trace)
    (haF : a.finish=p.finish) (hbF : b.finish=p.finish) :
    ∃ Q : Curve,Q.Simple ∧ Q.finish=p.finish ∧ Q.trace⊆a.trace ∧ Q.trace⊆b.trace := by
  obtain ⟨u,hu,huE⟩ := haT (show a.start∈a.trace from ⟨0,unitInterval.zero_mem,rfl⟩)
  obtain ⟨v,hv,hvE⟩ := hbT (show b.start∈b.trace from ⟨0,unitInterval.zero_mem,rfl⟩)
  have hu1 : u<1 := lt_of_le_of_ne hu.2 fun he=>by
    rw [he] at huE
    exact zero_ne_one (ha unitInterval.zero_mem unitInterval.one_mem (huE.symm.trans haF.symm))
  have hv1 : v<1 := lt_of_le_of_ne hv.2 fun he=>by
    rw [he] at hvE
    exact zero_ne_one (hb unitInterval.zero_mem unitInterval.one_mem (hvE.symm.trans hbF.symm))
  have hA := terminal_subarc_of_trace hp ha haT haF ⟨hu.1,hu1⟩ huE
  have hB := terminal_subarc_of_trace hp hb hbT hbF ⟨hv.1,hv1⟩ hvE
  let t := max u v
  have ht0 : 0≤t := hu.1.trans (le_max_left _ _)
  have ht1 : t<1 := max_lt hu1 hv1
  refine ⟨p.part t 1,N4_5B.simple_part hp ht0 ht1 le_rfl,?_,?_,?_⟩
  · rw [N1_1J.part_finish]; rfl
  · rw [←hA,N15_1.trace_part p ht0 ht1.le le_rfl,N15_1.trace_part p hu.1 hu.2 le_rfl]
    exact image_mono (Icc_subset_Icc_left (le_max_left _ _))
  · rw [←hB,N15_1.trace_part p ht0 ht1.le le_rfl,N15_1.trace_part p hv.1 hv.2 le_rfl]
    exact image_mono (Icc_subset_Icc_left (le_max_right _ _))

/-- Equality of the two directed probes in their common comparison
coordinate yields proper terminal suffixes of the holders in that
coordinate. The physical holders need agree only after their own mergers. -/
theorem holder_tails_of_probe_agreement {c d p q : Curve}
    (hc : c.Simple) (hd : d.Simple) (hp : p.Simple) (hq : q.Simple)
    (hm₁ : mergesAfter 0 c p) (hm₂ : mergesAfter 0 d q)
    {F G : SphereMap}
    (hF : ContinuousOn F p.trace) (hFi : InjOn F p.trace)
    (hG : ContinuousOn G q.trace) (hGi : InjOn G q.trace)
    (he : p.map F=q.map G) :
    ∃ u∈Ioo (0:ℝ) 1,∃ v∈Ioo (0:ℝ) 1,
      (c.part u 1).trace⊆p.trace ∧ (d.part v 1).trace⊆q.trace ∧
      (c.part u 1).map F=(d.part v 1).map G := by
  obtain ⟨r,-,hr⟩ := hm₁
  obtain ⟨s,-,hs⟩ := hm₂
  obtain ⟨t,ht,htail⟩ := tail_of_mergeAt hc hp hr
  obtain ⟨v,hv,hvtail⟩ := tail_of_mergeAt hd hq hs
  let a := c.part r 1
  let b := d.part s 1
  have ha : a.Simple := N4_5B.simple_part hc hr.1.1.le hr.1.2 le_rfl
  have hb : b.Simple := N4_5B.simple_part hd hs.1.1.le hs.1.2 le_rfl
  have haT : a.trace⊆p.trace := by
    change (c.part r 1).trace⊆p.trace
    rw [htail,N15_1.trace_part p ht.1.le ht.2.le le_rfl]
    exact image_mono (Icc_subset_Icc_left ht.1.le)
  have hbT : b.trace⊆q.trace := by
    change (d.part s 1).trace⊆q.trace
    rw [hvtail,N15_1.trace_part q hv.1.le hv.2.le le_rfl]
    exact image_mono (Icc_subset_Icc_left hv.1.le)
  have haF : a.finish=p.finish := by
    rw [show a=c.part r 1 from rfl,htail,N1_1J.part_finish]; rfl
  have hbF : b.finish=q.finish := by
    rw [show b=d.part s 1 from rfl,hvtail,N1_1J.part_finish]; rfl
  have hP := mapped_simple_on_trace hp hF hFi
  have hA := mapped_simple_on_trace ha (hF.mono haT) (hFi.mono haT)
  have hB := mapped_simple_on_trace hb (hG.mono hbT) (hGi.mono hbT)
  have haMap : (a.map F).trace=F '' a.trace :=
    N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (hF.mono haT)
  have hbMap : (b.map G).trace=G '' b.trace :=
    N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (hG.mono hbT)
  have hpMap : (p.map F).trace=F '' p.trace :=
    N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl hF
  have hqMap : (q.map G).trace=G '' q.trace :=
    N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl hG
  have hAT : (a.map F).trace⊆(p.map F).trace := by rw [haMap,hpMap]; exact image_mono haT
  have hBT : (b.map G).trace⊆(p.map F).trace := by rw [he,hbMap,hqMap]; exact image_mono hbT
  have hAF : (a.map F).finish=(p.map F).finish := by
    rw [(N59_2.map_endpoints (hF.mono haT)).2,(N59_2.map_endpoints hF).2,haF]
  have hBF : (b.map G).finish=(p.map F).finish := by
    rw [he,(N59_2.map_endpoints (hG.mono hbT)).2,(N59_2.map_endpoints hG).2,hbF]
  obtain ⟨Q,hQ,hQF,hQA,hQB⟩ := exists_common_tail hP hA hB hAT hBT hAF hBF
  have hQFc : Q.finish=F c.finish := by
    rw [hQF,(N59_2.map_endpoints hF).2,←haF,show a.finish=c.finish from N1_1J.part_finish _ _ _]
  have hQGd : Q.finish=G d.finish := by
    rw [hQF,he,(N59_2.map_endpoints hG).2,←hbF,show b.finish=d.finish from N1_1J.part_finish _ _ _]
  obtain ⟨u,hu,hru,huQ⟩ := mapped_terminal_arc hc hQ hr.1 (hF.mono haT) (hFi.mono haT)
    (haMap ▸ hQA) hQFc
  obtain ⟨z,hz,hsz,hzQ⟩ := mapped_terminal_arc hd hQ hs.1 (hG.mono hbT) (hGi.mono hbT)
    (hbMap ▸ hQB) hQGd
  refine ⟨u,hu,z,hz,?_,?_,huQ.trans hzQ.symm⟩
  · apply Subset.trans _ haT
    change (c.part u 1).trace⊆(c.part r 1).trace
    rw [N15_1.trace_part c hu.1.le hu.2.le le_rfl,N15_1.trace_part c hr.1.1.le hr.1.2.le le_rfl]
    exact image_mono (Icc_subset_Icc_left hru)
  · apply Subset.trans _ hbT
    change (d.part z 1).trace⊆(d.part s 1).trace
    rw [N15_1.trace_part d hz.1.le hz.2.le le_rfl,N15_1.trace_part d hs.1.1.le hs.1.2.le le_rfl]
    exact image_mono (Icc_subset_Icc_left hsz)

end IGBlueprint.Lib.N62_4
