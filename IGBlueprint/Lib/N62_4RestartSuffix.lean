import IGBlueprint.Lib.N62_4ProbeEvent
import IGBlueprint.Lib.N62_4RestartGeometry
import IGBlueprint.Lib.N62_4SuffixMap
import IGBlueprint.Lib.N62_4ZipComplex

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open StrongMarkov N4_6ClockAlive N4_6PrefixGeom N4_6LandingDensity

/-- The actual restarted path mapped into the original comparison
coordinate is the directed suffix of the original mapped path. The
zipping chart is injective on that entire future trace even though its
other real boundary fibers need not be singletons. -/
theorem restart_suffix_map {a b : Stage} (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W) (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    (haTop : a.life=⊤) (hbTop : b.life=⊤) (haS : N2_8.SimpleStage a)
    (haSimple : a.path.Simple) (hbSimple : b.path.Simple)
    {t : ℝ≥0} (ht0 : 0<t)
    (hTip : ∀ u : ℝ≥0,a.zipChart t (pt (b.η u))=pt (a.η (t+u)))
    (hFuture : a.future t=b.path.map (a.zipChart t))
    {F : SphereMap} {K : Set Sph} (hK : IsCompact K) (haK : a.path.trace⊆K)
    (hFc : ContinuousOn F K) (hFi : InjOn F K)
    (haN : ¬a.path.trace.Subsingleton) :
    ∃ s∈Ioo (0:ℝ) 1,
      (a.path.part 0 (cl a t)).map F=(a.path.map F).part 0 s ∧
      b.path.map (F ∘ a.zipChart t)=(a.path.map F).part s 1 ∧
      ContinuousOn (F ∘ a.zipChart t) b.path.trace ∧
      InjOn (F ∘ a.zipChart t) b.path.trace ∧
      (a.path.map F).run s=F (pt (a.η t)) ∧ MapsTo (a.zipChart t) b.path.trace K := by
  have ht : (t:ℝ≥0∞)<a.life := by rw [haTop]; exact ENNReal.coe_lt_top
  have haLife : 0<a.life := by rw [haTop]; exact ENNReal.zero_lt_top
  have hbLife : 0<b.life := by rw [hbTop]; exact ENNReal.zero_lt_top
  have haL := clock_raw_pos_alive ha haW ha0 haLife
  have hclt : cl a t∈Ioo (0:ℝ) 1 := by
    have hcl0 : cl a 0=0 := by unfold cl; simp only [NNReal.coe_zero,zero_div]; exact phr_zero haL
    exact ⟨hcl0 ▸ cl_strict ha haS haL (by rw [haTop]; exact ENNReal.coe_lt_top) ht ht0,
      cl_lt_one ha haS haL ht⟩
  have hFut : a.future t=a.path.part (cl a t) 1 := by
    unfold Stage.future
    rw [segment_eq_part ha haTop]
    exact N1_1.after_part a.path (Ioo_subset_Icc_self hclt)
      (N1_1.Lc_pos_of_ne (fun he=>zero_ne_one (haSimple unitInterval.zero_mem unitInterval.one_mem he)))
  have hBbar := N4_1.trace_path_subset hb
  have hZ := N4_6PostPhys.zipChart_geom ha haW ha0 ht0 ht
  have hZmap : MapsTo (a.zipChart t) b.path.trace K := by
    intro z hz
    have h := mem_image_of_mem (a.zipChart t) hz
    rw [←N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (hZ.1.mono hBbar),←hFuture,hFut,
      N15_1.trace_part _ hclt.1.le hclt.2.le le_rfl] at h
    exact haK (image_mono (Icc_subset_Icc_left hclt.1.le) h)
  have hZpole : a.zipChart t pole=pole := by
    obtain ⟨r,V,γ,hr,hV,hV0,hγ,hVE,-⟩ := N4_6Zip.exists_global_prefix ha haW ha0 ht
    exact (N4_6Zip.zipChart_of_global ht0 hγ hV hV0 hr hVE).2 N1_1.pole_mem_closure_half
  have hZi : InjOn (a.zipChart t) b.path.trace := by
    intro z hz w hw he
    obtain ⟨u,hu,rfl⟩ := hz
    obtain ⟨v,hv,rfl⟩ := hw
    rcases hu.2.lt_or_eq with hu1|hu1 <;> rcases hv.2.lt_or_eq with hv1|hv1
    · obtain ⟨j,hj,-,hje⟩ := exists_alive_time_of_run hb hbW hb0 hbLife ⟨hu.1,hu1⟩
      obtain ⟨l,hl,-,hle⟩ := exists_alive_time_of_run hb hbW hb0 hbLife ⟨hv.1,hv1⟩
      rw [hje,hle,hTip j,hTip l] at he
      have hej := haS.1 (by rw [haTop]; exact ENNReal.coe_lt_top)
        (by rw [haTop]; exact ENNReal.coe_lt_top) (OnePoint.coe_injective he)
      have hjl := add_left_cancel hej
      rw [hje,hle,hjl]
    · obtain ⟨j,hj,-,hje⟩ := exists_alive_time_of_run hb hbW hb0 hbLife ⟨hu.1,hu1⟩
      rw [hje,hTip j,hv1,show b.path.run 1=b.path.finish from rfl,finish_eq_endpoint hb,
        Stage.endPoint,if_pos hbTop,hZpole] at he
      exact (OnePoint.coe_ne_infty _ he).elim
    · obtain ⟨l,hl,-,hle⟩ := exists_alive_time_of_run hb hbW hb0 hbLife ⟨hv.1,hv1⟩
      rw [hle,hTip l,hu1,show b.path.run 1=b.path.finish from rfl,finish_eq_endpoint hb,
        Stage.endPoint,if_pos hbTop,hZpole] at he
      exact (OnePoint.coe_ne_infty _ he.symm).elim
    · rw [hu1,hv1]
  have hCompC := hFc.comp (hZ.1.mono hBbar) hZmap
  have hCompI := hFi.comp hZi hZmap
  obtain ⟨hMs,hMc,hMsu,hM0,hM1,hMrun,hMpart⟩ := N5_4.mapped_prefix_clock hK haK hFc hFi haN
  let A := N17_2Chart.comp F a.path.rep hFc (fun u=>haK (N17_2Chart.rep_mem_trace a.path u))
  let j : unitInterval := ⟨cl a t,Ioo_subset_Icc_self hclt⟩
  let s := (N4_3Rep.Phi A j:ℝ)
  have hs : s∈Ioo (0:ℝ) 1 := by
    constructor
    · have h := hMs (show (0:unitInterval)<j from hclt.1)
      rwa [hM0] at h
    · have h := hMs (show j<1 from hclt.2)
      rwa [hM1] at h
  have hpre := hMpart j
  have hrun := hMrun j
  change (a.path.map F).run s=F (a.path.run (cl a t)) at hrun
  rw [run_cl_eq ha haL] at hrun
  have hMap : b.path.map (F ∘ a.zipChart t)=(a.path.part (cl a t) 1).map F := by
    rw [←N17_2Chart.map_map (N4_1.isCompact_trace _) hK subset_rfl (hZ.1.mono hBbar) hZmap hFc,←hFuture,hFut]
  have hPartTrace : (a.path.part (cl a t) 1).trace⊆a.path.trace := by
    rw [N15_1.trace_part _ hclt.1.le hclt.2.le le_rfl]
    exact image_mono (Icc_subset_Icc_left hclt.1.le)
  have hPartK := hPartTrace.trans haK
  have hTrace : (b.path.map (F ∘ a.zipChart t)).trace⊆(a.path.map F).trace := by
    rw [hMap,N4_1.trace_map_compact hK hPartK hFc,N4_1.trace_map_compact hK haK hFc]
    exact image_mono hPartTrace
  have hSimple := mapped_simple_on_trace haSimple (hFc.mono haK) (hFi.mono haK)
  have hlocal := mapped_simple_on_trace hbSimple hCompC hCompI
  have hstart : (a.path.map F).run s=(b.path.map (F ∘ a.zipChart t)).start := by
    rw [hMap,(N59_2.map_endpoints (hFc.mono hPartK)).1,
      N1_1J.part_start,run_cl_eq ha haL]
    exact hrun
  have hfinish : (b.path.map (F ∘ a.zipChart t)).finish=(a.path.map F).finish := by
    rw [(N59_2.map_endpoints hCompC).2,(N59_2.map_endpoints (hFc.mono haK)).2]
    rw [finish_eq_endpoint ha,finish_eq_endpoint hb]
    have haEnd : a.endPoint=pole := by simp [Stage.endPoint,haTop]
    have hbEnd : b.endPoint=pole := by simp [Stage.endPoint,hbTop]
    rw [haEnd,hbEnd]
    change F (a.zipChart t pole)=F pole
    rw [hZpole]
  exact ⟨s,hs,hpre,(terminal_subarc_of_trace hSimple hlocal hTrace hfinish ⟨hs.1.le,hs.2⟩ hstart).symm,
    hCompC,hCompI,hrun,hZmap⟩

end IGBlueprint.Lib.N62_4
