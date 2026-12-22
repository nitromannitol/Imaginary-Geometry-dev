import IGBlueprint.Lib.N62_4CapacityMatch
import IGBlueprint.Lib.N62_4OrderedSubarc

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open StrongMarkov N4_6ClockAlive N4_6PrefixGeom N4_6LandingDensity

/-- The actual canonical prefix through a finite capacity clock has
exactly the spherical image of the finite stopped trace. -/
theorem capacity_prefix_trace {a : Stage} (ha : a.generated)
    (haW : Continuous a.W) (ha0 : a.W 0=0)
    (haTop : a.life=⊤) (haS : N2_8.SimpleStage a) (t : ℝ≥0) :
    (a.path.part 0 (cl a t)).trace=pt '' a.track t := by
  have hLife : 0<a.life := by rw [haTop]; exact ENNReal.zero_lt_top
  have hL := clock_raw_pos_alive ha haW ha0 hLife
  have hcl : StrictMono (cl a) := fun x y hxy=>cl_strict ha haS hL
    (by rw [haTop]; exact ENNReal.coe_lt_top) (by rw [haTop]; exact ENNReal.coe_lt_top) hxy
  have ht := cl_mem a t
  have ht1 := cl_lt_one ha haS hL (show (t:ℝ≥0∞)<a.life by rw [haTop]; exact ENNReal.coe_lt_top)
  rw [N15_1.trace_part a.path le_rfl ht.1 ht.2]
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨u,hul,hcu,heu⟩ := exists_alive_time_of_run ha haW ha0 hLife ⟨hv.1,hv.2.trans_lt ht1⟩
    have hu : u≤t := hcl.le_iff_le.mp (by rw [hcu]; exact hv.2)
    exact ⟨a.η u,⟨u,⟨by positivity,hu⟩,rfl⟩,heu.symm⟩
  · rintro ⟨w,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨cl a u,⟨(cl_mem a u).1,hcl.monotone hu.2⟩,run_cl_eq ha hL u⟩

/-- Restrict a bijective increasing capacity matching to any earlier
positive clock. The two directed mapped prefixes remain equal. -/
theorem matched_capacity_subprefix {a b : Stage} (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W) (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    (haTop : a.life=⊤) (hbTop : b.life=⊤) (haS : N2_8.SimpleStage a) (hbS : N2_8.SimpleStage b)
    (haSimple : a.path.Simple) (hbSimple : b.path.Simple)
    {F G : SphereMap} (hFc : ContinuousOn F a.path.trace) (hFi : InjOn F a.path.trace)
    (hGc : ContinuousOn G b.path.trace) (hGi : InjOn G b.path.trace)
    {P Q : ℝ≥0} {φ : ℝ≥0→ℝ≥0}
    (hφ : StrictMonoOn φ (Icc 0 P)) (hφm : MapsTo φ (Icc 0 P) (Icc 0 Q))
    (hφs : SurjOn φ (Icc 0 P) (Icc 0 Q)) (hφ0 : φ 0=0)
    (he : ∀ t∈Icc 0 P,F (pt (a.η t))=G (pt (b.η (φ t))))
    {t : ℝ≥0} (ht : t∈Ioc 0 P) :
    MapsTo φ (Icc 0 t) (Icc 0 (φ t)) ∧ SurjOn φ (Icc 0 t) (Icc 0 (φ t)) ∧
      (a.path.part 0 (cl a t)).map F=(b.path.part 0 (cl b (φ t))).map G := by
  have hSub : Icc 0 t⊆Icc 0 P := Icc_subset_Icc_right ht.2
  have htI : t∈Icc 0 P := ⟨ht.1.le,ht.2⟩
  have hm : MapsTo φ (Icc 0 t) (Icc 0 (φ t)) :=
    fun u hu=>⟨by positivity,hφ.monotoneOn (hSub hu) htI hu.2⟩
  have hs : SurjOn φ (Icc 0 t) (Icc 0 (φ t)) := by
    intro u hu
    obtain ⟨v,hv,he'⟩ := hφs ⟨hu.1,hu.2.trans (hφm htI).2⟩
    refine ⟨v,⟨hv.1,?_⟩,he'⟩
    by_contra! hn
    exact hu.2.not_gt (he' ▸ hφ htI hv hn)
  have haLife : 0<a.life := by rw [haTop]; exact ENNReal.zero_lt_top
  have hbLife : 0<b.life := by rw [hbTop]; exact ENNReal.zero_lt_top
  have hLa := clock_raw_pos_alive ha haW ha0 haLife
  have hLb := clock_raw_pos_alive hb hbW hb0 hbLife
  have hφt : 0<φ t := by rw [←hφ0]; exact hφ ⟨le_rfl,by positivity⟩ htI ht.1
  have hclp (a : Stage) (hL : 0<Curve.clock (PathMeasurable.raw a) 1)
      (hTop : a.life=⊤) (hS : N2_8.SimpleStage a) (hg : a.generated) {v : ℝ≥0} (hv : 0<v) :
      0<cl a v := by
    have h0 : cl a 0=0 := by unfold cl; simp only [NNReal.coe_zero,zero_div]; exact phr_zero hL
    rw [←h0]
    exact cl_strict hg hS hL (by rw [hTop]; exact ENNReal.coe_lt_top)
      (by rw [hTop]; exact ENNReal.coe_lt_top) hv
  have hpa := hclp a hLa haTop haS ha ht.1
  have hpb := hclp b hLb hbTop hbS hb hφt
  let A := a.path.part 0 (cl a t)
  let B := b.path.part 0 (cl b (φ t))
  have hAT : A.trace⊆a.path.trace := by
    rw [show A.trace=a.path.run '' Icc 0 (cl a t) from N15_1.trace_part _ le_rfl hpa.le (cl_mem a t).2]
    exact image_mono (Icc_subset_Icc_right (cl_mem a t).2)
  have hBT : B.trace⊆b.path.trace := by
    rw [show B.trace=b.path.run '' Icc 0 (cl b (φ t)) from N15_1.trace_part _ le_rfl hpb.le (cl_mem b (φ t)).2]
    exact image_mono (Icc_subset_Icc_right (cl_mem b (φ t)).2)
  have hAs := mapped_simple_on_trace (N4_5B.simple_part haSimple le_rfl hpa (cl_mem a t).2)
    (hFc.mono hAT) (hFi.mono hAT)
  have hBs := mapped_simple_on_trace (N4_5B.simple_part hbSimple le_rfl hpb (cl_mem b (φ t)).2)
    (hGc.mono hBT) (hGi.mono hBT)
  have hTrace : (A.map F).trace=(B.map G).trace := by
    rw [N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (hFc.mono hAT),
      N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (hGc.mono hBT),
      show A.trace=pt '' a.track t from capacity_prefix_trace ha haW ha0 haTop haS _,
      show B.trace=pt '' b.track (φ t) from capacity_prefix_trace hb hbW hb0 hbTop hbS _]
    ext z
    constructor
    · rintro ⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
      exact ⟨_,⟨_,⟨φ v,hm hv,rfl⟩,rfl⟩,(he v (hSub hv)).symm⟩
    · rintro ⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
      obtain ⟨w,hw,rfl⟩ := hs hv
      exact ⟨_,⟨_,⟨w,hw,rfl⟩,rfl⟩,he w (hSub hw)⟩
  have hStart : (A.map F).start=(B.map G).start := by
    rw [(N59_2.map_endpoints (hFc.mono hAT)).1,(N59_2.map_endpoints (hGc.mono hBT)).1]
    rw [show A.start=a.path.run 0 from N1_1J.part_start _ _ _,show B.start=b.path.run 0 from N1_1J.part_start _ _ _]
    have hcl0a : cl a 0=0 := by unfold cl; simp only [NNReal.coe_zero,zero_div]; exact phr_zero hLa
    have hcl0b : cl b 0=0 := by unfold cl; simp only [NNReal.coe_zero,zero_div]; exact phr_zero hLb
    have haRun := run_cl_eq ha hLa 0
    have hbRun := run_cl_eq hb hLb 0
    rw [hcl0a] at haRun
    rw [hcl0b] at hbRun
    rw [haRun,hbRun]
    simpa only [hφ0] using he 0 ⟨le_rfl,by positivity⟩
  have hEnd : (A.map F).finish=(B.map G).finish := by
    rw [(N59_2.map_endpoints (hFc.mono hAT)).2,(N59_2.map_endpoints (hGc.mono hBT)).2]
    rw [show A.finish=a.path.run (cl a t) from N1_1J.part_finish _ _ _,show B.finish=b.path.run (cl b (φ t)) from N1_1J.part_finish _ _ _]
    rw [run_cl_eq ha hLa,run_cl_eq hb hLb]
    exact he t htI
  have hEq := N7_1C.ofRaw_eq_of_range (N7_1C.injective_rep hAs) (N7_1C.injective_rep hBs)
    (by rw [←N7_1C.trace_eq_range,←N7_1C.trace_eq_range,hTrace])
    (by rw [←N17_2Chart.run_coe (A.map F) 0,←N17_2Chart.run_coe (B.map G) 0]; exact hStart)
    (by rw [←N17_2Chart.run_coe (A.map F) 1,←N17_2Chart.run_coe (B.map G) 1]; exact hEnd)
  exact ⟨hm,hs,by simpa only [N1_2.ofRaw_rep (N4_3Rep.hasRep _)] using hEq⟩

end IGBlueprint.Lib.N62_4
