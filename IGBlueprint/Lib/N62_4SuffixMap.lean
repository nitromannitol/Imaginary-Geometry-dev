import IGBlueprint.Lib.N62_4OrderedSubarc
import IGBlueprint.Lib.N5_4MappedPrefix
import IGBlueprint.Lib.N14_1GraphAgreement

set_option autoImplicit false
noncomputable section
open Set Topology Function
namespace IGBlueprint.Lib.N62_4

/-- On a directed terminal suffix of a simple curve, the physical
simple parameter is a strictly increasing continuous map, including
the final target. -/
theorem suffix_parameter {c : Curve} (hc : c.Simple) {s : ℝ} (hs : s∈Ico 0 1) :
    ∃ φ : unitInterval→unitInterval,StrictMono φ ∧ Continuous φ ∧
      (φ 0:ℝ)=s ∧ φ 1=1 ∧
      ∀ u : unitInterval,c.run (φ u)=(c.part s 1).run u := by
  let d := c.part s 1
  have hd := N4_5B.simple_part hc hs.1 hs.2 le_rfl
  have htrace : d.trace⊆c.trace := by
    rw [show d.trace=c.run '' Icc s 1 from N15_1.trace_part c hs.1 hs.2.le le_rfl]
    exact image_mono (Icc_subset_Icc_left hs.1)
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
  let s' : unitInterval := ⟨s,hs.1,hs.2.le⟩
  have h0 : φ 0=s' := hcr (by
    rw [hφ,←N17_2Chart.run_coe d 0,←N17_2Chart.run_coe c s']
    exact N1_1J.part_start c s 1)
  have h1 : φ 1=1 := hcr (by
    rw [hφ,←N17_2Chart.run_coe d 1,←N17_2Chart.run_coe c 1]
    exact N1_1J.part_finish c s 1)
  have hm := Continuous.strictMono_of_inj_boundedOrder hφc
    (by change φ 0≤φ 1; rw [h1]; exact (φ 0).2.2) hφi
  exact ⟨φ,hm,hφc,congrArg Subtype.val h0,h1,
    fun u=>by rw [N1_2.run_eq_rep c (φ u),N1_2.run_eq_rep d u,hφ]⟩

/-- A proper later stopped prefix of a mapped restart extends a
previous full simple physical path beyond its retained comparison
endpoint, with its actual directed middle subarc. -/
theorem suffix_mapped_cut {c d : Curve} (hc : c.Simple)
    {F : SphereMap} {K : Set Sph} (hK : IsCompact K) (hd : d.trace⊆K)
    (hFc : ContinuousOn F K) (hFi : InjOn F K) (hN : ¬d.trace.Subsingleton)
    {s p : ℝ} (hs : s∈Ico 0 1) (hp : p∈Ico s 1)
    (hEq : d.map F=c.part s 1)
    {t b : ℝ} (ht : 0≤t) (htb : t<b) (hb : b≤1)
    (hpoint : F (d.run t)=c.run p) :
    ∃ v : ℝ,p<v ∧ v≤1 ∧ (d.part 0 b).map F=c.part s v := by
  obtain ⟨hS,hC,hSurj,h0,h1,hRun,hPart⟩ := N5_4.mapped_prefix_clock hK hd hFc hFi hN
  obtain ⟨φ,hφ,hφc,hφ0,hφ1,hφRun⟩ := suffix_parameter hc hs
  let P := N17_2Chart.comp F d.rep hFc (fun u=>hd (N17_2Chart.rep_mem_trace d u))
  let σ : unitInterval := ⟨t,ht,htb.le.trans hb⟩
  let τ : unitInterval := ⟨b,ht.trans htb.le,hb⟩
  let v := (φ (N4_3Rep.Phi P τ):ℝ)
  have hσ : (φ (N4_3Rep.Phi P σ):ℝ)=p := by
    apply hc (φ (N4_3Rep.Phi P σ)).2 ⟨hs.1.trans hp.1,hp.2.le⟩
    rw [hφRun,←hEq,hRun σ]
    exact hpoint
  have hv : p<v := by rw [←hσ]; exact hφ (hS htb)
  have hv1 : v≤1 := (φ (N4_3Rep.Phi P τ)).2.2
  let e := (d.part 0 b).map F
  have he : e=(c.part s 1).part 0 (N4_3Rep.Phi P τ) := (hPart τ).trans (by rw [hEq])
  have hsimple : e.Simple := by
    rw [he]
    exact N4_5B.simple_part (N4_5B.simple_part hc hs.1 hs.2 le_rfl)
      le_rfl (show 0<(N4_3Rep.Phi P τ:ℝ) from by
        have h := hS (show (0:unitInterval)<τ from ht.trans_lt htb)
        rw [h0] at h; exact h) (N4_3Rep.Phi P τ).2.2
  have htrace : e.trace⊆c.trace := by
    rw [he]
    rw [N15_1.trace_part _ le_rfl (N4_3Rep.Phi P τ).2.1 (N4_3Rep.Phi P τ).2.2]
    apply Subset.trans (image_mono (Icc_subset_Icc_right (N4_3Rep.Phi P τ).2.2))
    change (c.part s 1).trace⊆c.trace
    rw [N15_1.trace_part c hs.1 hs.2.le le_rfl]
    exact image_mono (Icc_subset_Icc_left hs.1)
  have hstart : e.start=c.run s := by
    rw [he,N1_1J.part_start]
    exact N1_1J.part_start c s 1
  have hfinish : e.finish=c.run v := by
    rw [he,N1_1J.part_finish]
    exact (hφRun (N4_3Rep.Phi P τ)).symm
  exact ⟨v,hv,hv1,(ordered_subarc_of_trace hc hsimple htrace hs.1 (hp.1.trans_lt hv) hv1 hstart.symm hfinish.symm).symm⟩

end IGBlueprint.Lib.N62_4
