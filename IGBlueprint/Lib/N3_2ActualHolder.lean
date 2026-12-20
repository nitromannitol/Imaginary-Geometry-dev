import IGBlueprint.Lib.N5_3FixedHolderGraph

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N3_2
open IGBlueprint N5_3

/-- Physical branch agreement on one representative of each component
determines the oriented pasted curve. -/
theorem pasted_eq_of_representative_reads {c y z : Curve} {s : Side}
    (hc : c.Simple ∧ halfChord c) (hy : Pasted c y s) (hz : Pasted c z s)
    (he : ∀ i : SideDisks s c,
      (sideRepresentative i).branch y=(sideRepresentative i).branch z) : y=z := by
  have htrace : y.trace=z.trace := by
    rw [pasted_trace_components hy,pasted_trace_components hz]
    congr 1
    apply Set.iUnion_congr
    intro p
    apply Set.iUnion_congr
    intro hp
    let i := sideDiskOf hp.1 hp.2
    obtain ⟨hq,hs,hd⟩ := side_rep_info i
    obtain ⟨hf,hl⟩ := N5_3.times_of_dom hc hq hp.1 (show (sideRepresentative i).dom=p.dom from hd)
    have hentry : (sideRepresentative i).entry=p.entry :=
      hq.2.2.2.2.1.1.2.1.trans (by rw [hf]; exact hp.1.2.2.2.2.1.1.2.1.symm)
    have hexit : (sideRepresentative i).exit=p.exit :=
      hq.2.2.2.2.1.1.2.2.trans (by rw [hl]; exact hp.1.2.2.2.2.1.1.2.2.symm)
    have h := congrArg (fun C : Curve=>(C.map (sideRepresentative i).chart).trace) (he i)
    rw [pasted_chart_trace hy hq hs,pasted_chart_trace hz hq hs,hentry,hexit] at h
    exact h
  have h0 : y.rep 0=z.rep 0 := by
    rw [N7_1C.rep_zero,N7_1C.rep_zero]
    change y.start=z.start
    rw [hy.1.1,hz.1.1]
  have h1 : y.rep 1=z.rep 1 := by
    rw [N7_1C.rep_one,N7_1C.rep_one]
    change y.finish=z.finish
    rw [hy.1.2.1,hz.1.2.1]
  have h := N7_1C.ofRaw_eq_of_range (N7_1C.injective_rep hy.2.1) (N7_1C.injective_rep hz.2.1)
    (by rw [←N7_1C.trace_eq_range,←N7_1C.trace_eq_range,htrace]) h0 h1
  rwa [N17_2Chart.ofRaw_rep,N17_2Chart.ofRaw_rep] at h

set_option maxHeartbeats 600000 in
/-- For a genuine conditional pocket field, an actual pasted curve whose
component reads agree with the shifted field graphs has the holder law.
The agreement needs only a countable family of physical representatives. -/
theorem holder_of_actual_representative_reads {k d b : ℝ} (hk : ordinary k)
    {w v : Word} (hw : w.legal) (hv : v.legal) (hd : DiffBy k d w v)
    {s : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hm : SideThin s c)
    (hb : -2<b) (hsep : s.sign*lam k-d = -s.sign*lam k*(1+b))
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k w c P)
    {Y : HField→Curve} (hY : ∀ᵐ H ∂P,Pasted c (Y H) s)
    (hread : ∀ i : SideDisks s c,
      secondPocketPath k d b w (sideRepresentative i) =ᵐ[P] fun H=>(sideRepresentative i).branch (Y H)) :
    ∃ C : HField→Curve, Measurable C ∧ C=ᵐ[P] Y ∧ HolderLaw k v s b c (P.map Y) := by
  letI := N5_3.countable_disks (side:=s) hc
  obtain ⟨C,hCm,hC,hCa,hCr⟩ := fixed_holder_graph_explicit_reads hk hw hv hd hc hm hb hsep hP
  have hCgood : ∀ᵐ H ∂P,Pasted c (C H) s := by
    filter_upwards [hCa] with H ⟨hY,he⟩
    rw [he]
    exact N5_3.pasted hc hY hm
  have hreads (i : SideDisks s c) :
      ∀ᵐ H ∂P,(sideRepresentative i).branch (C H)=(sideRepresentative i).branch (Y H) := by
    obtain ⟨hp,hs,-⟩ := side_rep_info i
    filter_upwards [hCr _ hp hs,hread i] with H hC hY
    exact hC.symm.trans hY
  have he : C=ᵐ[P] Y := by
    filter_upwards [hCgood,hY,ae_all_iff.mpr hreads] with H hC hY hreads
    exact pasted_eq_of_representative_reads hc hC hY hreads
  refine ⟨C,hCm,he,?_⟩
  have hl := hC.1
  have hshift : Measurable (fun H : HField=>shift H (-d)) := N25_2.measurable_add_fld _
  rw [Measure.map_map measurable_fst (hCm.prodMk hshift)] at hl
  change HolderLaw k v s b c (P.map C) at hl
  rwa [Measure.map_congr he] at hl

end IGBlueprint.Lib.N3_2
