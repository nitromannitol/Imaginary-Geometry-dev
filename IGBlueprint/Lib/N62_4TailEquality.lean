import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N59_2MapSimple

set_option autoImplicit false
noncomputable section
open Set Topology Function
namespace IGBlueprint.Lib.N62_4

/-- A continuous injection on the trace is enough to preserve the
simplicity of the actual mapped curve. -/
theorem mapped_simple_on_trace {c : Curve} {F : SphereMap} (hc : c.Simple)
    (hF : ContinuousOn F c.trace) (hI : InjOn F c.trace) : (c.map F).Simple := by
  let p := N17_2Chart.comp F c.rep hF (fun t => N17_2Chart.rep_mem_trace c t)
  have he : c.map F=Curve.ofRaw p := N17_2Chart.map_eq
    (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run c)) subset_rfl hF
  rw [he]
  apply N4_5B.simple_ofRaw
  intro x y h
  apply N7_1C.injective_rep hc
  apply hI (N17_2Chart.rep_mem_trace c x) (N17_2Chart.rep_mem_trace c y)
  exact h

/-- A simple subarc whose trace lies in a simple curve and whose finish
is the curve's finish is the unique terminal suffix beginning at its start. -/
theorem terminal_subarc_of_trace {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    (htrace : d.trace⊆c.trace) (hfin : d.finish=c.finish)
    {t : ℝ} (ht : t∈Ico 0 1) (hst : c.run t=d.start) : c.part t 1=d := by
  have hcr := N7_1C.injective_rep hc
  have hdr := N7_1C.injective_rep hd
  have hex (u : unitInterval) : ∃ v : unitInterval,c.rep v=d.rep u := by
    have h : d.rep u∈c.trace := htrace (N17_2Chart.rep_mem_trace d u)
    rw [N7_1C.trace_eq_range] at h
    exact h
  choose φ hφ using hex
  have hqe : Topology.IsClosedEmbedding c.rep := c.rep.continuous.isClosedEmbedding hcr
  have hφc : Continuous φ := by
    rw [hqe.isEmbedding.continuous_iff]
    rw [show c.rep ∘ φ=d.rep from funext hφ]
    exact d.rep.continuous
  have hφi : Injective φ := fun a b hab => hdr (by rw [←hφ a,←hφ b,hab])
  let t' : unitInterval := ⟨t,ht.1,ht.2.le⟩
  have h0 : φ 0=t' := hcr (by rw [hφ,←N17_2Chart.run_coe d 0,←N17_2Chart.run_coe c t']; exact hst.symm)
  have h1 : φ 1=1 := hcr (by rw [hφ,←N17_2Chart.run_coe d 1,←N17_2Chart.run_coe c 1]; exact hfin)
  have hm : StrictMono φ := Continuous.strictMono_of_inj_boundedOrder hφc (by change φ 0 ≤ φ 1; rw [h1]; exact (φ 0).property.2) hφi
  have him : range φ=Icc t' 1 := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨u,rfl⟩
      exact ⟨h0 ▸ hm.monotone u.property.1,(φ u).property.2⟩
    · intro u hu
      have hu' : u∈Icc (φ 0) (φ 1) := by rwa [h0,h1]
      obtain ⟨v,hv,he⟩ := intermediate_value_Icc (show (0:unitInterval)≤1 from zero_le_one) hφc.continuousOn hu'
      exact ⟨v,he⟩
  have htTrace : (c.part t 1).trace=d.trace := by
    rw [N15_1.trace_part c ht.1 ht.2.le le_rfl,N7_1C.trace_eq_range d]
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      let v' : unitInterval := ⟨v,ht.1.trans hv.1,hv.2⟩
      have hv' : v'∈range φ := him.symm ▸ ⟨hv.1,hv.2⟩
      obtain ⟨u,hu⟩ := hv'
      exact ⟨u,by rw [←hφ u,hu,←N17_2Chart.run_coe c v']⟩
    · rintro ⟨u,rfl⟩
      have hu' : φ u∈Icc t' 1 := him ▸ mem_range_self u
      exact ⟨φ u,⟨hu'.1,hu'.2⟩,by rw [N17_2Chart.run_coe,hφ]⟩
  have hpart := N4_5B.simple_part hc ht.1 ht.2 le_rfl
  have hstart : (c.part t 1).start=d.start := (N1_1J.part_start _ _ _).trans hst
  have hend : (c.part t 1).finish=d.finish := (N1_1J.part_finish _ _ _).trans hfin.symm
  have he := N7_1C.ofRaw_eq_of_range (N7_1C.injective_rep hpart) hdr
    (by rw [←N7_1C.trace_eq_range,←N7_1C.trace_eq_range,htTrace])
    (by rw [←N17_2Chart.run_coe (c.part t 1) 0,←N17_2Chart.run_coe d 0]; exact hstart)
    (by rw [←N17_2Chart.run_coe (c.part t 1) 1,←N17_2Chart.run_coe d 1]; exact hend)
  simpa only [N1_2.ofRaw_rep (N4_3Rep.hasRep _)] using he

/-- A common simple reference trace ending at the target determines a
physical terminal suffix under each injective chart. The curve clock
may change under the chart, but the canonical terminal curve does not. -/
theorem mapped_terminal_arc {c Q : Curve} {F : SphereMap} {u : ℝ}
    (hc : c.Simple) (hQ : Q.Simple) (hu : u∈Ioo (0:ℝ) 1)
    (hFc : ContinuousOn F (c.part u 1).trace) (hFi : InjOn F (c.part u 1).trace)
    (htrace : Q.trace⊆F '' (c.part u 1).trace) (hfinish : Q.finish=F c.finish) :
    ∃ t∈Ioo (0:ℝ) 1,u≤t ∧ (c.part t 1).map F=Q := by
  let A := c.part u 1
  let B := A.map F
  have hA := N4_5B.simple_part hc hu.1.le hu.2 le_rfl
  have hB := mapped_simple_on_trace hA hFc hFi
  have hBt : B.trace=F '' A.trace := N4_1.trace_map_compact
    (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run A)) subset_rfl hFc
  have hQBt : Q.trace⊆B.trace := hBt.symm ▸ htrace
  have hBfin : B.finish=F c.finish := by
    rw [show B.finish=F A.finish from (N59_2.map_endpoints hFc).2, N1_1J.part_finish]
    rfl
  have hstartQ : Q.start∈Q.trace := ⟨0,unitInterval.zero_mem,rfl⟩
  obtain ⟨z,hz,hez⟩ := htrace hstartQ
  rw [show A.trace=c.run '' Icc u 1 from N15_1.trace_part c hu.1.le hu.2.le le_rfl] at hz
  obtain ⟨t,ht,htz⟩ := hz
  have htQ : F (c.run t)=Q.start := by rwa [htz]
  have ht1 : t<1 := by
    refine lt_of_le_of_ne ht.2 ?_
    intro h
    rw [h] at htQ
    exact zero_ne_one (hQ unitInterval.zero_mem unitInterval.one_mem (htQ.symm.trans hfinish.symm))
  let D := c.part t 1
  have hD := N4_5B.simple_part hc (hu.1.le.trans ht.1) ht1 le_rfl
  have hDA : D.trace⊆A.trace := by
    change (c.part t 1).trace⊆(c.part u 1).trace
    rw [N15_1.trace_part c (hu.1.le.trans ht.1) ht1.le le_rfl,N15_1.trace_part c hu.1.le hu.2.le le_rfl]
    exact image_mono (Icc_subset_Icc_left ht.1)
  have hFD := hFc.mono hDA
  have hFD' := mapped_simple_on_trace hD hFD (hFi.mono hDA)
  have hDt : (D.map F).trace⊆B.trace := by
    rw [N4_1.trace_map_compact (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run D)) subset_rfl hFD,hBt]
    exact image_mono hDA
  have hD0 : (D.map F).start=Q.start := by rw [(N59_2.map_endpoints hFD).1,N1_1J.part_start]; exact htQ
  have hD1 : (D.map F).finish=B.finish := by rw [(N59_2.map_endpoints hFD).2,N1_1J.part_finish,hBfin]; rfl
  obtain ⟨q,hq,hqE⟩ := hQBt hstartQ
  have hq1 : q<1 := lt_of_le_of_ne hq.2 fun h => zero_ne_one (hQ unitInterval.zero_mem unitInterval.one_mem
    (show Q.start=Q.finish from hqE.symm.trans ((show B.run q=B.finish by rw [h]; rfl).trans (hBfin.trans hfinish.symm))))
  have heQ := terminal_subarc_of_trace hB hQ hQBt (hfinish.trans hBfin.symm) ⟨hq.1,hq1⟩ hqE
  have heD := terminal_subarc_of_trace hB hFD' hDt hD1 ⟨hq.1,hq1⟩ (hqE.trans hD0.symm)
  exact ⟨t,⟨hu.1.trans_le ht.1,ht1⟩,ht.1,heD.symm.trans heQ⟩

end IGBlueprint.Lib.N62_4
