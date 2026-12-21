import IGBlueprint.Lib.N62_4TailEquality

set_option autoImplicit false
noncomputable section
open Set Topology Function
namespace IGBlueprint.Lib.N62_4

/-- A simple directed subarc contained in a simple curve is the unique
ordered subarc between its specified endpoints. -/
theorem ordered_subarc_of_trace {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    (htrace : d.trace⊆c.trace) {t v : ℝ}
    (ht : 0≤t) (htv : t<v) (hv : v≤1)
    (hst : c.run t=d.start) (hfin : c.run v=d.finish) : c.part t v=d := by
  have hcr := N7_1C.injective_rep hc
  have hdr := N7_1C.injective_rep hd
  have hex (u : unitInterval) : ∃ w : unitInterval,c.rep w=d.rep u := by
    have h := htrace (N17_2Chart.rep_mem_trace d u)
    rw [N7_1C.trace_eq_range] at h
    exact h
  choose φ hφ using hex
  have hqe : Topology.IsClosedEmbedding c.rep := c.rep.continuous.isClosedEmbedding hcr
  have hφc : Continuous φ := by
    rw [hqe.isEmbedding.continuous_iff]
    rw [show c.rep ∘ φ=d.rep from funext hφ]
    exact d.rep.continuous
  have hφi : Injective φ := fun a b hab=>hdr (by rw [←hφ a,←hφ b,hab])
  let t' : unitInterval := ⟨t,ht,htv.le.trans hv⟩
  let v' : unitInterval := ⟨v,ht.trans htv.le,hv⟩
  have h0 : φ 0=t' := hcr (by rw [hφ,←N17_2Chart.run_coe d 0,←N17_2Chart.run_coe c t']; exact hst.symm)
  have h1 : φ 1=v' := hcr (by rw [hφ,←N17_2Chart.run_coe d 1,←N17_2Chart.run_coe c v']; exact hfin.symm)
  have hm : StrictMono φ := Continuous.strictMono_of_inj_boundedOrder hφc
    (by change φ 0 ≤ φ 1; rw [h0,h1]; exact htv.le) hφi
  have him : range φ=Icc t' v' := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨u,rfl⟩
      exact ⟨h0 ▸ hm.monotone u.property.1,h1 ▸ hm.monotone u.property.2⟩
    · intro u hu
      have hu' : u∈Icc (φ 0) (φ 1) := by rwa [h0,h1]
      obtain ⟨w,hw,he⟩ := intermediate_value_Icc (show (0:unitInterval)≤1 from zero_le_one) hφc.continuousOn hu'
      exact ⟨w,he⟩
  have hT : (c.part t v).trace=d.trace := by
    rw [N15_1.trace_part c ht htv.le hv,N7_1C.trace_eq_range]
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      let w' : unitInterval := ⟨w,ht.trans hw.1,hw.2.trans hv⟩
      have hw' : w'∈range φ := him.symm ▸ ⟨hw.1,hw.2⟩
      obtain ⟨u,hu⟩ := hw'
      exact ⟨u,by rw [←hφ u,hu,←N17_2Chart.run_coe c w']⟩
    · rintro ⟨u,rfl⟩
      have hu' : φ u∈Icc t' v' := him ▸ mem_range_self u
      exact ⟨φ u,⟨hu'.1,hu'.2⟩,by rw [N17_2Chart.run_coe,hφ]⟩
  have hpart := N4_5B.simple_part hc ht htv hv
  have hstart : (c.part t v).start=d.start := (N1_1J.part_start _ _ _).trans hst
  have hend : (c.part t v).finish=d.finish := (N1_1J.part_finish _ _ _).trans hfin
  have he := N7_1C.ofRaw_eq_of_range (N7_1C.injective_rep hpart) hdr
    (by rw [←N7_1C.trace_eq_range,←N7_1C.trace_eq_range,hT])
    (by rw [←N17_2Chart.run_coe (c.part t v) 0,←N17_2Chart.run_coe d 0]; exact hstart)
    (by rw [←N17_2Chart.run_coe (c.part t v) 1,←N17_2Chart.run_coe d 1]; exact hend)
  simpa only [N1_2.ofRaw_rep (N4_3Rep.hasRep _)] using he

end IGBlueprint.Lib.N62_4
