import IGBlueprint.Lib.N62_4ActualStoppedExtension
import IGBlueprint.Lib.N1_1Pass

/-!
# Node 79.1: two stopped samples that agree along an arc go on together

A local form of `actual_stopped_prefix_extend` of node 62.4.  Only the arc of the first path
after the time `P0` is assumed to lie in the domain of the transition map, and the earlier parts
of both paths are assumed to stay away from it.
-/

set_option autoImplicit false
noncomputable section
open Set Topology Filter MeasureTheory Metric Complex
open scoped NNReal ENNReal ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N79_1
open IGBlueprint.Lib.N62_4 InteractingSLE
open N62_4ChartLaw StrongMarkov N4_6ClockAlive N4_6PrefixGeom N4_6LandingDensity
open QuantumZipper (H Hbar fwdMap fwdHull)

/-- The trace of an arc of a generated simple stage, in capacity clocks. -/
theorem capacity_arc_trace {a : Stage} (ha : a.generated)
    (haW : Continuous a.W) (ha0 : a.W 0=0)
    (haTop : a.life=⊤) (haS : N2_8.SimpleStage a) {t₀ t : ℝ≥0} (h : t₀≤t) :
    (a.path.part (cl a t₀) (cl a t)).trace=pt '' (a.η '' Icc t₀ t) := by
  have hLife : 0<a.life := by rw [haTop]; exact ENNReal.zero_lt_top
  have hL := clock_raw_pos_alive ha haW ha0 hLife
  have hcl : StrictMono (cl a) := fun x y hxy=>cl_strict ha haS hL
    (by rw [haTop]; exact ENNReal.coe_lt_top) (by rw [haTop]; exact ENNReal.coe_lt_top) hxy
  have ht1 := cl_lt_one ha haS hL (show (t:ℝ≥0∞)<a.life by rw [haTop]; exact ENNReal.coe_lt_top)
  rw [N15_1.trace_part a.path (cl_mem a t₀).1 (hcl.monotone h) (cl_mem a t).2]
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨u,hul,hcu,heu⟩ := exists_alive_time_of_run ha haW ha0 hLife
      ⟨(cl_mem a t₀).1.trans hv.1,hv.2.trans_lt ht1⟩
    have h1 : t₀≤u := hcl.le_iff_le.mp (by rw [hcu]; exact hv.1)
    have h2 : u≤t := hcl.le_iff_le.mp (by rw [hcu]; exact hv.2)
    exact ⟨a.η u,⟨u,⟨h1,h2⟩,rfl⟩,heu.symm⟩
  · rintro ⟨w,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨cl a u,⟨hcl.monotone hu.1,hcl.monotone hu.2⟩,run_cl_eq ha hL u⟩

/-- Two mapped arcs with the same image and the same ends are the same curve. -/
theorem mapped_arc_eq {a b : Stage} (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W) (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    (haTop : a.life=⊤) (hbTop : b.life=⊤) (haS : N2_8.SimpleStage a) (hbS : N2_8.SimpleStage b)
    (haSimple : a.path.Simple) (hbSimple : b.path.Simple)
    {F G : SphereMap} (hFc : ContinuousOn F a.path.trace) (hFi : InjOn F a.path.trace)
    (hGc : ContinuousOn G b.path.trace) (hGi : InjOn G b.path.trace)
    {t₀ t u₀ u : ℝ≥0} (ht : t₀<t) (hu : u₀<u)
    (hSet : F '' (pt '' (a.η '' Icc t₀ t))=G '' (pt '' (b.η '' Icc u₀ u)))
    (hStart : F (pt (a.η t₀))=G (pt (b.η u₀)))
    (hEnd : F (pt (a.η t))=G (pt (b.η u))) :
    (a.path.part (cl a t₀) (cl a t)).map F=(b.path.part (cl b u₀) (cl b u)).map G := by
  have hLa := clock_raw_pos_alive ha haW ha0 (show 0<a.life by rw [haTop]; exact ENNReal.zero_lt_top)
  have hLb := clock_raw_pos_alive hb hbW hb0 (show 0<b.life by rw [hbTop]; exact ENNReal.zero_lt_top)
  have hca : cl a t₀<cl a t := cl_strict ha haS hLa (by rw [haTop]; exact ENNReal.coe_lt_top)
    (by rw [haTop]; exact ENNReal.coe_lt_top) ht
  have hcb : cl b u₀<cl b u := cl_strict hb hbS hLb (by rw [hbTop]; exact ENNReal.coe_lt_top)
    (by rw [hbTop]; exact ENNReal.coe_lt_top) hu
  let A := a.path.part (cl a t₀) (cl a t)
  let B := b.path.part (cl b u₀) (cl b u)
  have hAT : A.trace⊆a.path.trace := by
    rw [show A.trace=a.path.run '' Icc (cl a t₀) (cl a t) from
      N15_1.trace_part _ (cl_mem a t₀).1 hca.le (cl_mem a t).2]
    exact image_mono (Icc_subset_Icc (cl_mem a t₀).1 (cl_mem a t).2)
  have hBT : B.trace⊆b.path.trace := by
    rw [show B.trace=b.path.run '' Icc (cl b u₀) (cl b u) from
      N15_1.trace_part _ (cl_mem b u₀).1 hcb.le (cl_mem b u).2]
    exact image_mono (Icc_subset_Icc (cl_mem b u₀).1 (cl_mem b u).2)
  have hAs := mapped_simple_on_trace (N4_5B.simple_part haSimple (cl_mem a t₀).1 hca (cl_mem a t).2)
    (hFc.mono hAT) (hFi.mono hAT)
  have hBs := mapped_simple_on_trace (N4_5B.simple_part hbSimple (cl_mem b u₀).1 hcb (cl_mem b u).2)
    (hGc.mono hBT) (hGi.mono hBT)
  have hTrace : (A.map F).trace=(B.map G).trace := by
    rw [N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (hFc.mono hAT),
      N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (hGc.mono hBT),
      show A.trace=pt '' (a.η '' Icc t₀ t) from capacity_arc_trace ha haW ha0 haTop haS ht.le,
      show B.trace=pt '' (b.η '' Icc u₀ u) from capacity_arc_trace hb hbW hb0 hbTop hbS hu.le]
    exact hSet
  have hS : (A.map F).start=(B.map G).start := by
    rw [(N59_2.map_endpoints (hFc.mono hAT)).1,(N59_2.map_endpoints (hGc.mono hBT)).1]
    rw [show A.start=a.path.run (cl a t₀) from N1_1J.part_start _ _ _,
      show B.start=b.path.run (cl b u₀) from N1_1J.part_start _ _ _]
    rw [run_cl_eq ha hLa,run_cl_eq hb hLb]
    exact hStart
  have hE : (A.map F).finish=(B.map G).finish := by
    rw [(N59_2.map_endpoints (hFc.mono hAT)).2,(N59_2.map_endpoints (hGc.mono hBT)).2]
    rw [show A.finish=a.path.run (cl a t) from N1_1J.part_finish _ _ _,
      show B.finish=b.path.run (cl b u) from N1_1J.part_finish _ _ _]
    rw [run_cl_eq ha hLa,run_cl_eq hb hLb]
    exact hEnd
  have hEq := N7_1C.ofRaw_eq_of_range (N7_1C.injective_rep hAs) (N7_1C.injective_rep hBs)
    (by rw [←N7_1C.trace_eq_range,←N7_1C.trace_eq_range,hTrace])
    (by rw [←N17_2Chart.run_coe (A.map F) 0,←N17_2Chart.run_coe (B.map G) 0]; exact hS)
    (by rw [←N17_2Chart.run_coe (A.map F) 1,←N17_2Chart.run_coe (B.map G) 1]; exact hE)
  simpa only [N1_2.ofRaw_rep (N4_3Rep.hasRep _)] using hEq

/-- `matched_landing_of_capacity` for a matching that starts at the time `P0`. -/
theorem matched_landing_local {a b : Stage} {w₁ w₂ : Word}
    (hb : N2_8.SimpleStage b) (htop : b.life=⊤)
    {P0 P Q : ℝ≥0} {φ : ℝ≥0→ℝ≥0}
    (hφ : StrictMonoOn φ (Icc P0 P))
    (hφm : MapsTo φ (Icc P0 P) (Icc (φ P0) Q))
    (hφs : SurjOn φ (Icc P0 P) (Icc (φ P0) Q))
    (hreal : ∀ r∈Ioc P0 P,(a.η r).im=0 ↔ (b.η (φ r)).im=0)
    {s : Side} {v : ℝ} {t : ℝ≥0} (ht : t∈Ioc P0 P)
    (hland : a.landingEnd w₁ s v t)
    (hbank : (b.η (φ t)).re∈s.ray)
    (hmark : (b.η (φ t)).re∉w₂.marks)
    (hcum : w₂.cum s |(b.η (φ t)).re|=v) :
    b.landingEnd w₂ s v (φ t) := by
  obtain ⟨-,hrec,-,-,u,hu,hint⟩ := hland
  have htI : t∈Icc P0 P := Ioc_subset_Icc_self ht
  have hmI : max u P0∈Icc P0 P := ⟨le_max_right _ _,max_le (hu.le.trans ht.2) (ht.1.le.trans ht.2)⟩
  have hmt : max u P0<t := max_lt hu ht.1
  have hφt : 0<φ t :=
    lt_of_le_of_lt (by positivity) (hφ (show P0∈Icc P0 P from ⟨le_rfl,ht.1.le.trans ht.2⟩) htI ht.1)
  have htL : (φ t:ℝ≥0∞)<b.life := by rw [htop]; exact ENNReal.coe_lt_top
  obtain ⟨s',hs'⟩ := hb.2.1 (φ t) hφt htL ((hreal t ht).mp hrec.1)
  have hEq : s'=s := by
    have hh := hs'.2.1
    cases s' <;> cases s <;> simp [Side.ray,Side.sign] at hh hbank ⊢ <;> linarith
  subst s'
  refine ⟨htL,hs',hmark,hcum,φ (max u P0),hφ hmI htI hmt,?_⟩
  intro r hr hz
  have hrI : r∈Icc (φ P0) Q :=
    ⟨(hφm hmI).1.trans hr.1.le,hr.2.le.trans (hφm htI).2⟩
  obtain ⟨z,hzI,rfl⟩ := hφs hrI
  have huz : max u P0<z := by
    by_contra! hn
    exact hr.1.not_ge (hφ.monotoneOn hzI hmI hn)
  have hzt : z<t := by
    by_contra! hn
    exact hr.2.not_ge (hφ.monotoneOn htI hzI hn)
  have hzP : z∈Ioc P0 P := ⟨(le_max_right _ _).trans_lt huz,hzI.2⟩
  exact hint z ⟨(le_max_left _ _).trans_lt huz,hzt⟩ ((hreal z hzP).mpr hz)

/-- The reflected transition of two stopped paths whose traces agree inside the domain of the
physical map. -/
theorem buffered_stopped_transition_local {a b : Stage}
    (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (ha0 : a.W 0=0)
    (hbW : Continuous b.W) (hb0 : b.W 0=0)
    {t u : ℝ≥0} (ht0 : 0<t) (ht : (t:ℝ≥0∞)<a.life)
    (hu : (u:ℝ≥0∞)<b.life)
    {K O : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K)
    (hK0 : 0∈K) (hKfull : IsPreconnected Kᶜ) (hKs : MapsTo conj K K)
    (hO : IsOpen O) {T : ℂ→ℂ} (hTd : DifferentiableOn ℂ T O)
    (hTi : InjOn T O) (hTH : MapsTo T (O∩H) H)
    (hTR : ∀ z∈O,z.im=0 → (T z).im=0)
    (hEqTrack : T '' (a.track t∩O)=b.track u∩T '' O)
    (hKO : MapsTo (zipComplex a t) (K∩Hbar) O)
    (hAccess : ∀ V : Set ℂ,IsOpen V → 0∈V →
      ∃ z∈V∩H,T (zipComplex a t z)∈H \ fwdHull b.toDrive.realDriver u) :
    ∃ U : Set ℂ,∃ G : ℂ→ℂ,IsOpen U ∧ MapsTo conj U U ∧ K⊆U ∧
      IsPreconnected (U∩H) ∧ MapsTo (zipComplex a t) (U∩Hbar) O ∧
      DifferentiableOn ℂ G U ∧ InjOn G U ∧ MapsTo G (U∩H) H ∧
      EqOn G (fwdMap b.toDrive.realDriver u ∘ T ∘ a.unzip t) (U∩H) ∧
      (∀ z∈U,G (conj z)=conj (G z)) ∧
      EqOn (b.unzip u ∘ G) (T ∘ a.unzip t) (U∩H) := by
  let Z := zipComplex a t
  let F := T ∘ Z
  obtain ⟨hZc,hZpt,hZe,hZd,hZi,hZm,hZ0⟩ := zipComplex_geom ha haW ha0 ht0 ht
  obtain ⟨V,hVo,hVs,hKV,hVO⟩ := exists_symmetric_zip_window hZc hKs hO hKO
  obtain ⟨δ,hδ,hδV⟩ := hK.exists_cthickening_subset_open hVo hKV
  let A := thickening δ K
  have hAV : A⊆V := (thickening_subset_cthickening _ _).trans hδV
  obtain ⟨U,hUo,hUc,hUsc,hUne,hKU,hUA,hUs⟩ :=
    exists_buffered_domain hK hKc hK0 hKfull hKs isOpen_thickening
      (self_subset_thickening hδ K)
  have hUV : U⊆V := hUA.trans hAV
  obtain ⟨L,hLb,hLd,hL0,hLp,hLs⟩ :=
    symmetric_disk hUo hUc.2 hUsc hUne (hKU hK0) hUs
  have hUpper := (symmetric_disk_upper_image hLb hLd hLp hLs).2
  have hInterval := symmetric_disk_real_section hLb hLd.continuousOn hLs
  have hUZ : MapsTo Z (U∩Hbar) O := fun z hz=>hVO ⟨hUV hz.1,hz.2⟩
  have hSub : U∩H⊆U∩Hbar := fun z hz=>⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩
  have hFc : ContinuousOn F (U∩Hbar) :=
    hTd.continuousOn.comp (hZc.mono inter_subset_right) hUZ
  have hFd : DifferentiableOn ℂ F (U∩H) :=
    hTd.comp (hZd.mono inter_subset_right) (hUZ.mono_left hSub)
  have hFi : InjOn F (U∩H) := fun z hz w hw he=>
    hZi hz.2 hw.2 (hTi (hUZ (hSub hz)) (hUZ (hSub hw)) he)
  have hPhysical : MapsTo F (U∩H) (H \ b.track u) := by
    intro z hz
    have h := hZm hz.2
    refine ⟨hTH ⟨hUZ (hSub hz),h.1⟩,?_⟩
    intro he
    have he' : F z∈b.track u∩T '' O := ⟨he,⟨_,hUZ (hSub hz),rfl⟩⟩
    rw [←hEqTrack] at he'
    obtain ⟨w,⟨hw,hwO⟩,he⟩ := he'
    have heZ : w=zipComplex a t z := hTi hwO (hUZ (hSub hz)) he
    have hf := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace ha.1 ht
    have hTrackz : zipComplex a t z∈a.track t := by rw [←heZ]; exact hw
    exact h.2 (hf.symm ▸ ⟨h.1,Or.inl (subset_closure hTrackz)⟩)
  obtain ⟨z,hz,hzlive⟩ := hAccess U hUo (hKU hK0)
  have hLive := connected_image_live hb hu hUpper (hFc.mono hSub) hPhysical hz hzlive
  have hBound : Bornology.IsBounded (F '' (U∩H)) := by
    have hD : IsCompact (cthickening δ K∩Hbar) :=
      hK.cthickening.inter_right QuantumZipper.isClosed_Hbar
    have hDm : MapsTo Z (cthickening δ K∩Hbar) O :=
      fun z hz=>hVO ⟨hδV hz.1,hz.2⟩
    have hFc' : ContinuousOn F (cthickening δ K∩Hbar) :=
      hTd.continuousOn.comp (hZc.mono inter_subset_right) hDm
    exact (hD.image_of_continuousOn hFc').isBounded.subset
      (image_mono fun z hz=>⟨thickening_subset_cthickening _ _ (hUA hz.1),QuantumZipper.H_subset_Hbar hz.2⟩)
  have hBoundary (y : ℝ) (hy : (y:ℂ)∈U) : F y∉H \ fwdHull b.toDrive.realDriver u := by
    have hyb : (y:ℂ)∈Hbar := by simp [Hbar]
    rcases zip_boundary_real_or_track ha haW ha0 ht0 ht (hZpt y hyb).symm with he|he
    · intro h
      exact (ne_of_gt h.1) (hTR _ (hUZ ⟨hy,hyb⟩) he)
    · intro h
      have hf := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hb.1 hu
      have hm : T (zipComplex a t y)∈b.track u∩T '' O := by
        rw [←hEqTrack]; exact ⟨_,⟨he,hUZ ⟨hy,hyb⟩⟩,rfl⟩
      exact h.2 (hf.symm ▸ ⟨h.1,Or.inl (subset_closure hm.1)⟩)
  obtain ⟨G,hGd,hGi,hGm,hGE,hGs,hInv⟩ :=
    stopped_window hb hbW hb0 hu hUo hUs hInterval hFc hFd hFi hLive hBound hBoundary
  have hEq : EqOn F (T ∘ a.unzip t) (U∩H) := fun z hz=>congrArg T (hZe hz.2)
  refine ⟨U,G,hUo,hUs,hKU,hUpper,hUZ,hGd,hGi,hGm,?_,hGs,hInv.trans hEq⟩
  exact hGE.trans (fun z hz=>congrArg (fwdMap b.toDrive.realDriver u) (hEq hz))

/-- `grounded_stopped_window` when the traces agree only inside the domain. -/
theorem grounded_stopped_window_local {a b : Stage}
    (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (ha0 : a.W 0=0)
    (hbW : Continuous b.W) (hb0 : b.W 0=0)
    {t u : ℝ≥0} (ht0 : 0<t) (hu0 : 0<u)
    (ht : (t:ℝ≥0∞)<a.life) (hu : (u:ℝ≥0∞)<b.life)
    {s : Side} (haRec : N2_8.NewRecord a s t) (hbRec : N2_8.NewRecord b s u)
    {K O : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K)
    (hK0 : (0:ℂ)∈K) (hKfull : IsPreconnected Kᶜ) (hKs : MapsTo conj K K)
    (hO : IsOpen O) {T : ℂ→ℂ} (hTd : DifferentiableOn ℂ T O)
    (hTi : InjOn T O) (hTH : MapsTo T (O∩H) H)
    (hTR : ∀ z∈O,z.im=0 → (T z).im=0)
    (hTipO : a.η t∈O)
    (hEqTrack : T '' (a.track t∩O)=b.track u∩T '' O)
    (hKO : MapsTo (zipComplex a t) (K∩Hbar) O)
    (hTip : T ((a.η t).re:ℂ)=((b.η u).re:ℂ))
    (hNear : ∀ᶠ y : ℝ in 𝓝[{y | s.sign*(a.η t).re<s.sign*y}] (a.η t).re,
      (y:ℂ)∈O ∧ s.sign*(b.η u).re<s.sign*(T y).re)
    {θ : ℂ→ℝ} (hθ : Lift O T θ)
    (hθR : ∀ y : ℝ,(y:ℂ)∈O → θ y=0)
    {k : ℝ} {h₁ h₂ : HField}
    (hField : let V : Window := ⟨O∩H,hO.inter QuantumZipper.isOpen_H⟩
      restrictField V h₁=coordField V T θ (chi k) h₂) :
    ∃ U : Set ℂ,∃ P : ℂ→ℂ,∃ μ : ℂ→ℝ,
      ∃ hU : IsOpen U,MapsTo conj U U ∧ K⊆U ∧
      DifferentiableOn ℂ P U ∧ InjOn P U ∧ P 0=0 ∧ 0<deriv P 0 ∧
      (∀ z∈U,P (conj z)=conj (P z)) ∧ MapsTo P (U∩H) H ∧
      MapsTo P (U∩Hbar) Hbar ∧
      MapsTo (zipComplex a t) (U∩Hbar) O ∧
      EqOn (zipComplex b u ∘ P) (T ∘ zipComplex a t) (U∩Hbar) ∧
      Lift (U∩H) P μ ∧
      (∀ V : Set ℂ,IsOpen V → (0:ℂ)∈V →
        ∃ p : ℝ,(p:ℂ)∈V ∧ Tendsto μ (𝓝[U∩H] (p:ℂ)) (𝓝 0)) ∧
      (let V : Window := ⟨U∩H,hU.inter QuantumZipper.isOpen_H⟩;
        restrictField V (a.active k h₁ t)=coordField V P μ (chi k) (b.active k h₂ u)) := by
  let x := (a.η t).re
  let y := (b.η u).re
  let J := {v : ℝ | s.sign*x<s.sign*v}
  let L := 𝓝[J] x
  let Q := fun v : ℝ=>(T v).re
  obtain ⟨p,hpLim,hp⟩ := forward_access ha haW ha0 ht0 ht haRec
  obtain ⟨q,hqLim,hq⟩ := forward_access hb hbW hb0 hu0 hu hbRec
  have hxO : (x:ℂ)∈O := by
    exact (show a.η t=(x:ℂ) from Complex.ext rfl (by simp [haRec.1])) ▸ hTipO
  have hJcl : x∈closure J := by
    cases s
    · change x∈closure {v : ℝ | Side.left.sign*x<Side.left.sign*v}
      rw [show {v : ℝ | Side.left.sign*x<Side.left.sign*v}=Iio x by ext v; simp [Side.sign],closure_Iio]
      exact (show x≤x from le_rfl)
    · change x∈closure {v : ℝ | Side.right.sign*x<Side.right.sign*v}
      rw [show {v : ℝ | Side.right.sign*x<Side.right.sign*v}=Ioi x by ext v; simp [Side.sign],closure_Ioi]
      exact (show x≤x from le_rfl)
  haveI : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hJcl
  have hQLim : Tendsto Q L (𝓝[{v | s.sign*y<s.sign*v}] y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,hNear.mono fun z hz=>hz.2⟩
    have h := continuous_re.continuousAt.comp
      ((hTd.continuousOn.continuousAt (hO.mem_nhds hxO)).comp continuous_ofReal.continuousAt)
    change ContinuousAt Q x at h
    have he : Q x=y := by change (T x).re=y; rw [hTip,ofReal_re]
    rw [←he]
    exact h.tendsto.mono_left nhdsWithin_le_nhds
  have hNearLive : ∀ᶠ z : ℝ in L,(z:ℂ)∈O ∧ ∃ v,QuantumZipper.IsForwardSol b.toDrive.realDriver (T z) u v := by
    filter_upwards [hNear] with z hz
    have hr : T z=(Q z:ℂ) := Complex.ext rfl (by simp [hTR z hz.1 (ofReal_im z)])
    exact ⟨hz.1,hr.symm ▸ (hq (Q z) hz.2).2.2.1⟩
  have hAccess := matched_forward_access ha haW ha0 hbW ht0 ht haRec hO hTd hTH hNearLive
  obtain ⟨U,P,hU,hUs,hKU,hUc,hUZ,hPd,hPi,hPH,hPE,hPs,hInv⟩ :=
    buffered_stopped_transition_local ha hb haW ha0 hbW hb0 ht0 ht hu hK hKc hK0 hKfull hKs
      hO hTd hTi hTH hTR hEqTrack hKO hAccess
  have hpCLim : Tendsto (fun z : ℝ=>(p z:ℂ)) L (𝓝 0) :=
    (continuous_ofReal.tendsto' 0 0 ofReal_zero).comp hpLim
  have hqCLim : Tendsto (fun z : ℝ=>(q (Q z):ℂ)) L (𝓝 0) :=
    (continuous_ofReal.tendsto' 0 0 ofReal_zero).comp (hqLim.comp hQLim)
  let μ := fun z=>-N37_3.logTerm a.toDrive.realDriver t z+
      θ (a.unzip t z)+N37_3.logTerm b.toDrive.realDriver u (P z)
  have hAnchor : ∀ᶠ z : ℝ in L,P (p z)=(q (Q z):ℂ) ∧
      Tendsto μ (𝓝[U∩H] (p z:ℂ)) (𝓝 0) := by
    have hU0 := hKU hK0
    have hpU : ∀ᶠ z : ℝ in L,(p z:ℂ)∈U := hpCLim (hU.mem_nhds hU0)
    filter_upwards [self_mem_nhdsWithin,hNear,hpU] with z hz hzNear hzU
    have hreal : T z=(Q z:ℂ) := Complex.ext rfl (by simp [hTR z hzNear.1 (ofReal_im z)])
    obtain ⟨v,hv⟩ := (hp z hz).2.2.1
    obtain ⟨w,hw⟩ := (hq (Q z) hzNear.2).2.2.1
    obtain ⟨he,hlim⟩ := stopped_bank_anchor ha haW ha0 hbW ht0 ht hU hO hTd hθ.1 hPd
      hUZ hPE hInv hPH hTH hzU (hp z hz).2.1 hreal (hθR z hzNear.1) hv hw
    exact ⟨he.trans (hq (Q z) hzNear.2).2.2.2,hlim⟩
  obtain ⟨hP0,hPp⟩ := normalize_stopped_window hU (hKU hK0) hPd hPi hPH hPs
    hpCLim hqCLim (hAnchor.mono fun z hz=>hz.1)
  obtain ⟨hPbar,hClosed⟩ := stopped_closed_transition ha hb haW ha0 hbW hb0
    ht0 hu0 ht hu hU hTd hPd hPH hPs hUZ hInv
  have hA : MapsTo (a.unzip t) (U∩H) O := by
    intro z hz
    rw [←(zipComplex_geom ha haW ha0 ht0 ht).2.2.1 hz.2]
    exact hUZ ⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩
  have hLive : MapsTo (T ∘ a.unzip t) (U∩H) (H \ fwdHull b.toDrive.realDriver u) := by
    intro z hz
    rw [←hInv hz]
    exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull
      (hbW.comp continuous_real_toNNReal) (by simpa [Drive.realDriver] using hb0)
      u.coe_nonneg (hPH hz)
  have hμLift := stopped_transition_lift haW ha0 hbW hb0 (hU.inter QuantumZipper.isOpen_H) hO
    inter_subset_right hTd hθ hA hLive hPE
  let V : Window := ⟨O∩H,hO.inter QuantumZipper.isOpen_H⟩
  let D : Window := ⟨U∩H,hU.inter QuantumZipper.isOpen_H⟩
  have hAM : MapsTo (a.unzip t) (points D) (points V) := fun z hz=>
    ⟨hA hz,QuantumZipper.RS.fwdMapInv_mem_H (haW.comp continuous_real_toNNReal)
      (by simpa [Drive.realDriver] using ha0) t.coe_nonneg hz.2⟩
  have hField' := stopped_common_field haW ha0 hbW hb0 (D:=D) (V:=V)
    inter_subset_right inter_subset_right (hTd.mono inter_subset_left) (hTi.mono inter_subset_left)
    hTH (hθ.1.mono inter_subset_left) (hPd.mono inter_subset_left) (hPi.mono inter_subset_left)
    hPH hμLift.1 hAM hInv (fun _ _=>rfl) hField
  refine ⟨U,P,μ,hU,hUs,hKU,hPd,hPi,hP0,hPp,hPs,hPH,hPbar,hUZ,hClosed,hμLift,?_,hField'⟩
  intro V' hV' hV'0
  obtain ⟨z,hz,hzAnchor⟩ := (show ∀ᶠ z : ℝ in L,(p z:ℂ)∈V' ∧
    P (p z)=(q (Q z):ℂ) ∧ Tendsto μ (𝓝[U∩H] (p z:ℂ)) (𝓝 0) from
    Filter.Eventually.and (hpCLim.eventually (hV'.mem_nhds hV'0)) hAnchor).exists
  exact ⟨p z,hz,hzAnchor.2⟩

/-- Two usual samples that agree along an arc ending after a real contact go on together. -/
theorem actual_stopped_arc_extend {k : ℝ} {a b : Stage}
    (ha : a.generated) (hb : b.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    (haTop : a.life=⊤) (hbTop : b.life=⊤)
    (haS : N2_8.SimpleStage a) (hbS : N2_8.SimpleStage b)
    (haSimple : a.path.Simple) (hbSimple : b.path.Simple)
    {w₁ w₂ : Word} (hw₁ : w₁.ready) (hw₂ : w₂.ready)
    {h₁ h₂ : HField} {C : Set (Word × (Curve × HField))}
    (hCarrierA : (w₁,(a,h₁))∈restartCarrier k C)
    (hCarrierB : (w₂,(b,h₂))∈restartCarrier k C)
    (hForceA : (w₁,a)∈forceCarrier) (hForceB : (w₂,b)∈forceCarrier)
    {O : Set ℂ} (hO : IsOpen O) {T : ℂ→ℂ} (hTd : DifferentiableOn ℂ T O)
    (hTi : InjOn T O) (hTH : MapsTo T (O∩H) H)
    (hTR : ∀ z∈O,(T z).im=0 ↔ z.im=0)
    (hOrd : StrictMonoOn (fun z : ℝ=>(T z).re) (ofReal ⁻¹' O))
    (hTside : ∀ z : ℝ,(z:ℂ)∈O → ∀ s : Side,z∈s.ray → (T z).re∈s.ray)
    {θ : ℂ→ℝ} (hθ : Lift O T θ) (hθR : ∀ v : ℝ,(v:ℂ)∈O → θ v=0)
    (hField : let V : Window := ⟨O∩H,hO.inter QuantumZipper.isOpen_H⟩
      restrictField V h₁=coordField V T θ (chi k) h₂)
    (hNoMark : ∀ z : ℝ,(z:ℂ)∈O → z≠0 → z∉w₁.marks ∧ (T z).re∉w₂.marks)
    (hCumulative : ∀ z : ℝ,(z:ℂ)∈O → ∀ s : Side,z∈s.ray →
      w₁.cum s |z|=w₂.cum s |(T z).re|)
    (hLocal : ∀ z : ℝ,(z:ℂ)∈O → ∀ s : Side,z∈s.ray →
      ∃ B : Set ℂ,IsOpen B ∧ (z:ℂ)∈B ∧ B⊆O ∧
        ∀ y : ℝ,(y:ℂ)∈B → y∈s.ray ∧ y∉w₁.marks ∧ w₁.cum s |y|=w₁.cum s |z|)
    {G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside→Curve}
    {S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve→Curve}
    {E : ∀ i : DiskRadii,(ℕ→ℝ) × HField→Fld (diskRadiiNest i).middle.inside}
    (hReady : ∀ p∈C,p.1.ready)
    (hTest : ∀ p∈C,∀ᵐ X ∂gauss,∀ i,(p.1,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord p.1,E i (X,p.2.2))=S i (X,p.2.1))
    (hCode : ∀ i X (L : Launch),L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈Hbar ∧
        Tendsto (fun u=>pt (primCode X u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
      (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,c)=L.segment (diskRadiiNest i) c) ∧
        ∀ h,E i (X,h)=L.localField (diskRadiiNest i) k h)
    {F G' : SphereMap} {K₁ K₂ : Set Sph} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hA : a.path.trace⊆K₁) (hB : b.path.trace⊆K₂)
    (hFc : ContinuousOn F K₁) (hFi : InjOn F K₁)
    (hGc : ContinuousOn G' K₂) (hGi : InjOn G' K₂)
    (hPhysical : ∀ z∈O∩Hbar,pt z∈K₁ ∧ pt (T z)∈K₂ ∧ F (pt z)=G' (pt (T z)))
    {P0 P Q : ℝ≥0} {φ : ℝ≥0→ℝ≥0}
    (hφ : StrictMonoOn φ (Icc P0 P)) (hφm : MapsTo φ (Icc P0 P) (Icc (φ P0) Q))
    (hφs : SurjOn φ (Icc P0 P) (Icc (φ P0) Q)) (hφP : φ P=Q)
    (hOutA : ∀ τ∈Icc 0 P0,a.η τ∉O)
    (hOutB : ∀ τ∈Icc 0 (φ P0),b.η τ∉T '' O)
    (hRet : ∀ τ∈Ioc P0 P,a.η τ∈O)
    (hMatch : ∀ τ∈Ioc P0 P,T (a.η τ)=b.η (φ τ))
    (hStart : F (pt (a.η P0))=G' (pt (b.η (φ P0))))
    {x : ℝ≥0} (hx : x∈Ioc P0 P) (hxReal : (a.η x).im=0)
    (hxLast : ∀ τ∈Ioc x P,(a.η τ).im≠0) :
    ∃ P' Q' : ℝ≥0,P<P' ∧ Q<Q' ∧ F (pt (a.η P'))=G' (pt (b.η Q')) ∧
      (a.path.part (cl a P0) (cl a P')).map F=
        (b.path.part (cl b (φ P0)) (cl b Q')).map G' := by
  have hxL : (x:ℝ≥0∞)<a.life := by rw [haTop]; exact ENNReal.coe_lt_top
  have hx0 : 0<x := lt_of_le_of_lt (by positivity) hx.1
  obtain ⟨s,hxRec⟩ := haS.2.1 x hx0 hxL hxReal
  have hxR : a.η x=((a.η x).re:ℂ) := Complex.ext rfl (by simp [hxReal])
  have hxO : ((a.η x).re:ℂ)∈O := hxR ▸ hRet x hx
  obtain ⟨B,hBo,hBx,hBO,hBank⟩ := hLocal _ hxO s hxRec.2.1
  obtain ⟨t,ht,d,R,hd,hR,htLand,hOld,hSpan,hRealBound,hClear,hRO⟩ :=
    exists_near_landing_ball ha haW ha0 haTop haS hx0 hx.2 hxReal hxLast hBo
      (hxR.symm ▸ hBx) hBO hBank
  have htO : a.η t∈O := hRO (by
    rw [mem_closedBall,dist_eq_norm]; exact hOld t ⟨le_rfl,ht.2⟩)
  have hP0t : P0<t := by
    by_contra! h
    exact hOutA t ⟨by positivity,h⟩ htO
  let u := φ t
  have htI : t∈Icc P0 P := ⟨hP0t.le,ht.2.trans hx.2⟩
  have htJ : t∈Ioc P0 P := ⟨hP0t,htI.2⟩
  have hP0I : P0∈Icc P0 P := ⟨le_rfl,hP0t.le.trans htI.2⟩
  have hP0u : φ P0<u := hφ hP0I htI hP0t
  have hu0 : 0<u := lt_of_le_of_lt (by positivity) hP0u
  have huL : (u:ℝ≥0∞)<b.life := by rw [hbTop]; exact ENNReal.coe_lt_top
  have htL : (t:ℝ≥0∞)<a.life := by rw [haTop]; exact ENNReal.coe_lt_top
  have hReal (τ : ℝ≥0) (hτ : τ∈Ioc P0 P) :
      (a.η τ).im=0 ↔ (b.η (φ τ)).im=0 := by rw [←hMatch τ hτ]; exact (hTR _ (hRet τ hτ)).symm
  have htReal := htLand.2.1.1
  have htR : a.η t=((a.η t).re:ℂ) := Complex.ext rfl (by simp [htReal])
  have htRO : ((a.η t).re:ℂ)∈O := htR ▸ htO
  have huReal := (hReal t htJ).mp htReal
  have hTip : T ((a.η t).re:ℂ)=((b.η u).re:ℂ) := by
    rw [←htR,hMatch t htJ]
    exact Complex.ext rfl (by simp [huReal])
  have huBank : (b.η u).re∈s.ray := by
    have hh := hTside _ htRO s htLand.2.1.2.1
    rwa [hTip,ofReal_re] at hh
  have htNe : (a.η t).re≠0 := by
    intro hz
    have h := htLand.2.1.2.1
    simp [Side.ray,hz] at h
  have huMark := (hNoMark _ htRO htNe).2
  rw [hTip,ofReal_re] at huMark
  have huCum := hCumulative _ htRO s htLand.2.1.2.1
  rw [hTip,ofReal_re,htLand.2.2.2.1] at huCum
  have huLand := matched_landing_local hbS hbTop hφ hφm hφs hReal htJ htLand huBank huMark huCum.symm
  let a' := futureStage a t
  let b' := futureStage b u
  obtain ⟨ha',haTop',haW',ha0',haS',hTipA,hFutureA,hEA⟩ := restart_geometry hCarrierA haTop haS htLand
  obtain ⟨hb',hbTop',hbW',hb0',hbS',hTipB,hFutureB,hEB⟩ := restart_geometry hCarrierB hbTop hbS huLand
  have hReadyA := hReady _ hEA
  have hReadyB := hReady _ hEB
  have hOpen := landing_opening_pair hw₁.1 hw₂.1 ha hb hForceA hForceB haTop hbTop htLand huLand
  let p' := P-t
  let q' := Q-u
  let x' := x-t
  have htx : t≤x := ht.2
  have hq₀ : x'≤p' := tsub_le_tsub_right hx.2 _
  have hShift (v : ℝ≥0) (hv : v≤p') : t+v≤P := by
    rw [add_comm]
    exact (le_tsub_iff_right htI.2).mp hv
  have hShiftX : t+x'=x := add_tsub_cancel_of_le htx
  have hOld' (v : ℝ≥0) (hv : v∈Icc 0 x') : ‖a.η (t+v)-a.η x‖≤R := by
    apply hOld
    refine ⟨le_add_of_nonneg_right hv.1,?_⟩
    rw [add_comm]
    exact (le_tsub_iff_right htx).mp hv.2
  have hSpan' (v : ℝ≥0) (hv : v∈Ioc 0 p') (hreal : (a.η (t+v)).im=0) :
      (a.η (t+v)).re∈s.ray ∧ s.sign*((a.η (t+v)).re-(a.η t).re)≤d :=
    hSpan (t+v) ⟨lt_add_of_pos_right _ hv.1,hShift v hv.2⟩ hreal
  have hAfter' (v : ℝ≥0) (hv : v∈Ioc x' p') : (a.η (t+v)).im≠0 :=
    hxLast (t+v) ⟨hShiftX ▸ add_lt_add_right hv.1 t,hShift v hv.2⟩
  obtain ⟨K,hK,hKc,hKfull,hKs,hK0,hKRet,hKO,hMarkA,hForward⟩ :=
    retained_restart_piece ha ha' haW ha0 haTop haTop' haS haS' hForceA hq₀ ht.1
      htLand.2.1 hTipA hReadyA.1 hd hSpan' hClear (by rw [hShiftX]; exact hxReal) hAfter'
      hOld' hRealBound hRO (fun v hv=>hRet _ ⟨hP0t.trans_le le_self_add,hShift v hv.2⟩)
  have hTipA0 : a'.path.start=pt 0 := by
    have hL := clock_raw_pos_alive ha' haW' ha0' (by rw [haTop']; exact ENNReal.zero_lt_top)
    have hc0 : cl a' 0=0 := by unfold cl; simp only [NNReal.coe_zero,zero_div]; exact phr_zero hL
    change a'.path.run 0=pt 0
    rw [←hc0,run_cl_eq ha' hL,ha'.1.1]
  have hTipB0 : b'.path.start=pt 0 := by
    have hL := clock_raw_pos_alive hb' hbW' hb0' (by rw [hbTop']; exact ENNReal.zero_lt_top)
    have hc0 : cl b' 0=0 := by unfold cl; simp only [NNReal.coe_zero,zero_div]; exact phr_zero hL
    change b'.path.run 0=pt 0
    rw [←hc0,run_cl_eq hb' hL,hb'.1.1]
  have hAFin : a'.path.finish=pole := by rw [finish_eq_endpoint ha',Stage.endPoint,if_pos haTop']
  have hBFin : b'.path.finish=pole := by rw [finish_eq_endpoint hb',Stage.endPoint,if_pos hbTop']
  have ha'N : ¬a'.path.trace.Subsingleton := fun h=>
    OnePoint.coe_ne_infty (0:ℂ) (h (show pt (0:ℂ) ∈ a'.path.trace from ⟨0,unitInterval.zero_mem,hTipA0⟩)
      (show pole ∈ a'.path.trace from ⟨1,unitInterval.one_mem,hAFin⟩))
  have hb'N : ¬b'.path.trace.Subsingleton := fun h=>
    OnePoint.coe_ne_infty (0:ℂ) (h (show pt (0:ℂ) ∈ b'.path.trace from ⟨0,unitInterval.zero_mem,hTipB0⟩)
      (show pole ∈ b'.path.trace from ⟨1,unitInterval.one_mem,hBFin⟩))
  have ha'Simple : a'.path.Simple := (N4_5I.path_good ha' haS' haTop').1
  have hb'Simple : b'.path.Simple := (N4_5I.path_good hb' hbS' hbTop').1
  have hUp : ∀ τ∈Ioc P0 t,τ∈Ioc P0 P := fun τ hτ=>⟨hτ.1,hτ.2.trans htI.2⟩
  have hEqTrack : T '' (a.track t∩O)=b.track u∩T '' O := by
    ext z
    constructor
    · rintro ⟨_,⟨⟨τ,hτ,rfl⟩,hwO⟩,rfl⟩
      have h0 : P0<τ := by
        by_contra! h
        exact hOutA τ ⟨hτ.1,h⟩ hwO
      have hτP := hUp τ ⟨h0,hτ.2⟩
      refine ⟨⟨φ τ,⟨by positivity,?_⟩,(hMatch τ hτP).symm⟩,⟨_,hwO,rfl⟩⟩
      exact hφ.monotoneOn (Ioc_subset_Icc_self hτP) htI hτ.2
    · rintro ⟨⟨σ,hσ,rfl⟩,hzO⟩
      have h0 : φ P0<σ := by
        by_contra! h
        exact hOutB σ ⟨hσ.1,h⟩ hzO
      obtain ⟨τ,hτ,he⟩ := hφs ⟨h0.le,hσ.2.trans (hφm htI).2⟩
      have hτ0 : P0<τ := by
        refine lt_of_le_of_ne hτ.1 ?_
        rintro rfl
        exact absurd (he ▸ h0) (lt_irrefl _)
      have hτt : τ≤t := by
        by_contra! h
        exact hσ.2.not_gt (he ▸ hφ htI hτ h)
      refine ⟨a.η τ,⟨⟨τ,⟨by positivity,hτt⟩,rfl⟩,hRet τ ⟨hτ0,hτ.2⟩⟩,?_⟩
      rw [hMatch τ ⟨hτ0,hτ.2⟩,he]
  have hNear : ∀ᶠ z : ℝ in 𝓝[{z | s.sign*(a.η t).re<s.sign*z}] (a.η t).re,
      (z:ℂ)∈O ∧ s.sign*(b.η u).re<s.sign*(T z).re := by
    have hnear : ∀ᶠ z : ℝ in 𝓝 ((a.η t).re),(z:ℂ)∈O :=
      continuous_ofReal.continuousAt.tendsto (hO.mem_nhds htRO)
    filter_upwards [self_mem_nhdsWithin,hnear.filter_mono nhdsWithin_le_nhds] with z hz hzO
    refine ⟨hzO,?_⟩
    rw [←show (T ((a.η t).re:ℂ)).re=(b.η u).re by rw [hTip,ofReal_re]]
    cases s
    · have h : z<(a.η t).re := by simpa [Side.sign] using hz
      simpa [Side.sign] using hOrd hzO htRO h
    · have h : (a.η t).re<z := by simpa [Side.sign] using hz
      simpa [Side.sign] using hOrd htRO hzO h
  obtain ⟨U,L,μ,hU,hUs,hKU,hLd,hLi,hL0,hLp,hLs,hLH,hLbar,hUZ,hClosed,hLift,hGround,hActive⟩ :=
    grounded_stopped_window_local ha hb haW ha0 hbW hb0 ht.1 hu0 htL huL
      htLand.2.1 huLand.2.1 hK hKc hK0 hKfull hKs hO hTd hTi hTH (fun z hz=>(hTR z hz).2)
      htO hEqTrack hKO hTip hNear hθ hθR hField
  let ψ := fun v : ℝ≥0=>φ (t+v)-u
  have htv (v : ℝ≥0) (hv : v≤p') : t+v∈Icc P0 P := ⟨hP0t.le.trans le_self_add,hShift v hv⟩
  have huψ (v : ℝ≥0) (hv : v≤p') : u≤φ (t+v) := hφ.monotoneOn htI (htv v hv) le_self_add
  have hψBack : ∀ v∈Icc 0 p',u+ψ v=φ (t+v) := fun v hv=>add_tsub_cancel_of_le (huψ v hv.2)
  have hψm : MapsTo ψ (Icc 0 p') (Icc 0 q') := fun v hv=>
    ⟨by positivity,tsub_le_tsub_right (hφm (htv v hv.2)).2 u⟩
  have hψs : SurjOn ψ (Icc 0 p') (Icc 0 q') := by
    intro w hw
    have huQ : u≤Q := (hφm htI).2
    have hwQ : u+w≤Q := by
      rw [add_comm]; exact (le_tsub_iff_right huQ).1 hw.2
    obtain ⟨τ,hτ,he⟩ := hφs (show u+w∈Icc (φ P0) Q from ⟨hP0u.le.trans le_self_add,hwQ⟩)
    have htτ : t≤τ := by
      by_contra! h
      exact (le_self_add : u≤u+w).not_gt (he ▸ hφ hτ htI h)
    refine ⟨τ-t,⟨by positivity,tsub_le_tsub_right hτ.2 _⟩,?_⟩
    change φ (t+(τ-t))-u=w
    rw [add_tsub_cancel_of_le htτ,he,add_tsub_cancel_left]
  have hψ0 : ψ 0=0 := by change φ (t+0)-u=0; rw [add_zero]; exact tsub_self _
  have hψPos : ∀ v∈Ioc 0 p',0<ψ v := fun v hv=>
    tsub_pos_of_lt (hφ htI (htv v hv.2) (lt_add_of_pos_right _ hv.1))
  have hMatch' (v : ℝ≥0) (hv : v∈Icc 0 p') : T (a.η (t+v))=b.η (u+ψ v) := by
    rw [hψBack v hv]
    exact hMatch _ ⟨hP0t.trans_le le_self_add,hShift v hv.2⟩
  have hAhead (v : ℝ) (hvO : (v:ℂ)∈O) (hv : s.sign*(a.η t).re<s.sign*v) :
      s.sign*(b.η u).re<s.sign*(T v).re := by
    rw [←show (T ((a.η t).re:ℂ)).re=(b.η u).re by rw [hTip,ofReal_re]]
    cases s
    · have hh : v<(a.η t).re := by simpa [Side.sign] using hv
      simpa [Side.sign] using hOrd hvO htRO hh
    · have hh : (a.η t).re<v := by simpa [Side.sign] using hv
      simpa [Side.sign] using hOrd htRO hvO hh
  have hAlive (v : ℝ≥0) (hv : v∈Ioc 0 p') (hreal : (a'.η v).im=0) :
      (b.η (u+ψ v)).im=0 ∧
      ∃ f,QuantumZipper.IsForwardSol b.toDrive.realDriver (b.η (u+ψ v)) u f := by
    have hrealA := (restart_real_iff ha ha' haW ha0 haTop haS ht.1 hTipA haTop' hv.1).mp hreal
    obtain ⟨s',hRec⟩ := haS.2.1 (t+v) (hv.1.trans_le le_add_self) (by rw [haTop]; exact ENNReal.coe_lt_top) hrealA
    have hside := (hSpan' v hv hrealA).1
    have he : s'=s := by
      have hh := hRec.2.1
      cases s <;> cases s' <;> simp [Side.sign,Side.ray] at hh hside ⊢ <;> linarith
    subst s'
    have hrec := hRec.2.2 t (lt_add_of_pos_right _ hv.1) htReal
    have hAreal : a.η (t+v)=((a.η (t+v)).re:ℂ) := Complex.ext rfl (by simp [hrealA])
    have hAO : ((a.η (t+v)).re:ℂ)∈O := hAreal ▸ hRet _ ⟨hP0t.trans_le le_self_add,hShift v hv.2⟩
    have hrealB : (b.η (u+ψ v)).im=0 := by
      rw [←hMatch' v ⟨hv.1.le,hv.2⟩,hAreal]
      exact (hTR _ hAO).2 (ofReal_im _)
    obtain ⟨f,hflim,hf⟩ := forward_access hb hbW hb0 hu0 huL huLand.2.1
    have hh := hAhead _ hAO hrec
    rw [←hAreal,hMatch' v ⟨hv.1.le,hv.2⟩] at hh
    have hrealB' : b.η (u+ψ v)=((b.η (u+ψ v)).re:ℂ) := Complex.ext rfl (by simp [hrealB])
    exact ⟨hrealB,hrealB'.symm ▸ (hf _ hh).2.2.1⟩
  obtain ⟨hEqTips,hRetB⟩ := restart_retained_pair ha hb ha' hb' haW ha0 hbW hb0
    haTop hbTop haTop' hbTop' haS hbS ht.1 hu0 hTipA hTipB hKU hL0 hLs hLH hClosed
    hψm hψs hψ0 hψPos hKRet hMatch' hAlive
  have hMarkB : ∀ y∈(b.reword w₂ u).marks,(y:ℂ)∈L '' K → y=0 := by
    apply stopped_image_marks_clear hb hbW hb0 hbTop hForceB hu0 huLand.2.1 hReadyB.1 hKU hUs hLi hL0 hLs hClosed
    intro y hy hy0
    obtain ⟨v,hv,he,hvPos⟩ := hForward y hy
    let z := (a.η t).re+s.sign*v
    have hzO : (z:ℂ)∈O := he ▸ hKO ⟨hy,by simp [Hbar]⟩
    have hzSide := (hClear v ⟨hvPos hy0,hv.2⟩).1
    have hzNe : z≠0 := fun h=>by simp [z,h,Side.ray] at hzSide
    have hsign : s.sign*z>s.sign*(a.η t).re := by
      dsimp [z]; rw [mul_add,←mul_assoc,show s.sign*s.sign=1 by cases s <;> norm_num [Side.sign],one_mul]
      linarith [hvPos hy0]
    have hyT : T z=((T z).re:ℂ) := Complex.ext rfl (by simp [(hTR _ hzO).2 (ofReal_im z)])
    refine ⟨(T z).re,?_,hAhead z hzO hsign,(hNoMark _ hzO hzNe).2⟩
    rw [he]
    exact hyT
  have hAret : (a'.path.part 0 (cl a' p')).trace⊆pt '' K := by
    rw [capacity_prefix_trace ha' haW' ha0' haTop' haS']
    exact image_mono hKRet
  have hBret : (b'.path.part 0 (cl b' q')).trace⊆pt '' (L '' K) := by
    rw [capacity_prefix_trace hb' hbW' hb0' hbTop' hbS']
    exact image_mono hRetB
  have hNS (c : Stage) (hc : c.generated) (hcW : Continuous c.W) (hc0 : c.W 0=0) (hcTop : c.life=⊤) :
      ¬c.path.trace.Subsingleton := by
    have hL := clock_raw_pos_alive hc hcW hc0 (show 0<c.life by rw [hcTop]; exact ENNReal.zero_lt_top)
    have h0 : cl c 0=0 := by unfold cl; simp only [NNReal.coe_zero,zero_div]; exact phr_zero hL
    have hS : c.path.run 0=pt 0 := by rw [←h0,run_cl_eq hc hL,hc.1.1]
    have hF : c.path.finish=pole := by rw [finish_eq_endpoint hc,Stage.endPoint,if_pos hcTop]
    exact fun h=>OnePoint.coe_ne_infty (0:ℂ) (h (show pt (0:ℂ) ∈ c.path.trace from ⟨0,unitInterval.zero_mem,hS⟩)
      (show pole ∈ c.path.trace from ⟨1,unitInterval.one_mem,hF⟩))
  have haN := hNS a ha haW ha0 haTop
  have hbN := hNS b hb hbW hb0 hbTop
  obtain ⟨s₁,-,-,-,hCompA,hInjA,-,hZMapA⟩ :=
    restart_suffix_map ha ha' haW haW' ha0 ha0' haTop haTop' haS haSimple ha'Simple ht.1
      hTipA hFutureA hK₁ hA hFc hFi haN
  obtain ⟨s₂,-,-,-,hCompB,hInjB,-,hZMapB⟩ :=
    restart_suffix_map hb hb' hbW hbW' hb0 hb0' hbTop hbTop' hbS hbSimple hb'Simple hu0
      hTipB hFutureB hK₂ hB hGc hGi hbN
  obtain ⟨i,A,B,hAv,hBv,hSeg,-,-,hP,hAvoid₁,hAvoid₂⟩ :=
    buffered_common_launch hK hKc hK0 hKfull hKs hU hKU hLd hLi hL0 hLp hLs hLH hLift
      hReadyA hReadyB hMarkA hMarkB hGround hActive hTipA0 hTipB0
      (N4_1.trace_path_subset ha') (N4_1.trace_path_subset hb') hOpen (hTest _ hEA) (hTest _ hEB) hCode
      ⟨(cl_mem a' p').1,cl_lt_one ha' haS' (clock_raw_pos_alive ha' haW' ha0' (by rw [haTop']; exact ENNReal.zero_lt_top))
        (by rw [haTop']; exact ENNReal.coe_lt_top)⟩
      ⟨(cl_mem b' q').1,cl_lt_one hb' hbS' (clock_raw_pos_alive hb' hbW' hb0' (by rw [hbTop']; exact ENNReal.zero_lt_top))
        (by rw [hbTop']; exact ENNReal.coe_lt_top)⟩ hAret hBret
  let AA := closure half∩(a.zipChart t)⁻¹' K₁
  let BB := closure half∩(b.zipChart u)⁻¹' K₂
  obtain ⟨hAcomp,hAcont⟩ := compact_composed_window hK₁ hFc (N4_6PostPhys.zipChart_geom ha haW ha0 ht.1 htL).1
  obtain ⟨hBcomp,hBcont⟩ := compact_composed_window hK₂ hGc (N4_6PostPhys.zipChart_geom hb hbW hb0 hu0 huL).1
  have hAR : a'.path.trace⊆AA := fun z hz=>⟨N4_1.trace_path_subset ha' hz,hZMapA hz⟩
  have hBR : b'.path.trace⊆BB := fun z hz=>⟨N4_1.trace_path_subset hb' hz,hZMapB hz⟩
  have hPhys' (z : ℂ) (hz : z∈U∩Hbar) :
      pt z∈AA ∧ pt (L z)∈BB ∧ (F ∘ a.zipChart t) (pt z)=(G' ∘ b.zipChart u) (pt (L z)) := by
    have hZ := hUZ hz
    have haZ := zipComplex_geom ha haW ha0 ht.1 htL
    have hbZ := zipComplex_geom hb hbW hb0 hu0 huL
    have hz' : zipComplex a t z∈Hbar := by
      have h := (N4_6PostPhys.zipChart_geom ha haW ha0 ht.1 htL).2.1 (N1_1.pt_mem_cl hz.2)
      rw [←haZ.2.1 _ hz.2] at h
      exact N1_1.mem_closure_half h
    have hp := hPhysical _ ⟨hZ,hz'⟩
    have hE := hClosed hz
    change zipComplex b u (L z)=T (zipComplex a t z) at hE
    refine ⟨⟨N1_1.pt_mem_cl hz.2,?_⟩,⟨N1_1.pt_mem_cl (hLbar hz),?_⟩,?_⟩
    · change a.zipChart t (pt z)∈K₁
      rw [←haZ.2.1 _ hz.2]; exact hp.1
    · change b.zipChart u (pt (L z))∈K₂
      rw [←hbZ.2.1 _ (hLbar hz),hE]; exact hp.2.1
    · change F (a.zipChart t (pt z))=G' (b.zipChart u (pt (L z)))
      rw [←haZ.2.1 _ hz.2,←hbZ.2.1 _ (hLbar hz),hE]
      exact hp.2.2
  have hAmap : MapsTo A.embed (closure (onSphere (diskRadiiNest i).outer.inside)) AA := by
    intro z hz
    obtain ⟨v,hv,he,he'⟩ := hP z hz
    rw [he]
    exact (hPhys' v hv).1
  have hBmap : MapsTo B.embed (closure (onSphere (diskRadiiNest i).outer.inside)) BB := by
    intro z hz
    obtain ⟨v,hv,he,he'⟩ := hP z hz
    rw [he']
    exact (hPhys' v hv).2.1
  have hEq : EqOn ((F ∘ a.zipChart t) ∘ A.embed) ((G' ∘ b.zipChart u) ∘ B.embed)
      (closure (onSphere (diskRadiiNest i).outer.inside)) := by
    intro z hz
    obtain ⟨v,hv,he,he'⟩ := hP z hz
    change (F ∘ a.zipChart t) (A.embed z)=(G' ∘ b.zipChart u) (B.embed z)
    rw [he,he']
    exact (hPhys' v hv).2.2
  have hcp1 : cl a' p'<1 := cl_lt_one ha' haS'
    (clock_raw_pos_alive ha' haW' ha0' (by rw [haTop']; exact ENNReal.zero_lt_top))
    (by rw [haTop']; exact ENNReal.coe_lt_top)
  have hcq1 : cl b' q'<1 := cl_lt_one hb' hbS'
    (clock_raw_pos_alive hb' hbW' hb0' (by rw [hbTop']; exact ENNReal.zero_lt_top))
    (by rw [hbTop']; exact ENNReal.coe_lt_top)
  obtain ⟨b₁,e₁,hb₁,hb1,he₁,he1,hCurve⟩ := launch_agreement_extends (diskRadiiNest_valid i) hAv hBv
    hTipA0 hTipB0 (N4_1.trace_path_subset ha') (N4_1.trace_path_subset hb') hSeg hcp1 hcq1
    hAvoid₁ hAvoid₂ hAcomp hBcomp hAcont hBcont hAmap hBmap hEq
  obtain ⟨hSm,-,-,hS0,-,hSrun,hSpart⟩ := N5_4.mapped_prefix_clock (c := a'.path) (F := F ∘ a.zipChart t)
    (N4_1.isCompact_trace _) subset_rfl hCompA hInjA ha'N
  obtain ⟨hTm,-,hTs,hT0,-,hTrun,hTpart⟩ := N5_4.mapped_prefix_clock (c := b'.path) (F := G' ∘ b.zipChart u)
    (N4_1.isCompact_trace _) subset_rfl hCompB hInjB hb'N
  have hXs := mapped_simple_on_trace ha'Simple hCompA hInjA
  have hYs := mapped_simple_on_trace hb'Simple hCompB hInjB
  set X := a'.path.map (F ∘ a.zipChart t) with hX
  set Y := b'.path.map (G' ∘ b.zipChart u) with hY
  generalize hSA : (N4_3Rep.Phi (N17_2Chart.comp (F ∘ a.zipChart t) a'.path.rep hCompA
    (fun u => N17_2Chart.rep_mem_trace a'.path u))) = SA at *
  generalize hSB : (N4_3Rep.Phi (N17_2Chart.comp (G' ∘ b.zipChart u) b'.path.rep hCompB
    (fun u => N17_2Chart.rep_mem_trace b'.path u))) = SB at *
  have hcp0 : 0≤cl a' p' := (cl_mem a' p').1
  obtain ⟨v,-,hvc,-⟩ := exists_alive_time_of_run ha' haW' ha0'
    (show 0<a'.life by rw [haTop']; exact ENNReal.zero_lt_top)
    (show (cl a' p'+b₁)/2∈Ico (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
  have hpv : p'<v := by
    by_contra! h
    have := cl_mono a' h
    linarith
  have hvb : cl a' v<b₁ := by rw [hvc]; linarith
  have hpvc : cl a' p'<cl a' v := by rw [hvc]; linarith
  let β : unitInterval := ⟨b₁,(hcp0.trans_lt hb₁).le,hb1⟩
  let ε : unitInterval := ⟨e₁,((cl_mem b' q').1.trans_lt he₁).le,he1⟩
  let sv : unitInterval := ⟨cl a' v,cl_mem a' v⟩
  let sp : unitInterval := ⟨cl a' p',cl_mem a' p'⟩
  let sq : unitInterval := ⟨cl b' q',cl_mem b' q'⟩
  have hXY : X.part 0 (SA β)=Y.part 0 (SB ε) := by
    rw [←hSpart β,←hTpart ε]; exact hCurve
  have hα0 : (0:ℝ)<SA β := by
    have h := hSm (show (0:unitInterval)<β from hcp0.trans_lt hb₁)
    rw [hS0] at h; exact h
  have hcut (γ : unitInterval) (hγ : (γ:ℝ)≤SA β) :
      ∃ δ : unitInterval,(δ:ℝ)=SB ε*(γ/SA β) ∧ X.part 0 γ=Y.part 0 δ := by
    have hr : (γ:ℝ)/SA β∈unitInterval :=
      ⟨div_nonneg γ.2.1 hα0.le,(div_le_one hα0).2 hγ⟩
    refine ⟨⟨_,unitInterval.mul_mem (SB ε).2 hr⟩,rfl,?_⟩
    have h := congrArg (fun c : Curve=>c.part 0 ((γ:ℝ)/SA β)) hXY
    rw [N1_1.part_part X (SA β).2 hr,N1_1.part_part Y (SB ε).2 hr,
      mul_div_cancel₀ _ hα0.ne'] at h
    exact h
  have hsvβ : (SA sv:ℝ)≤SA β := hSm.monotone (show sv≤β from hvb.le)
  have hspsv : (SA sp:ℝ)<SA sv := hSm (show sp<sv from hpvc)
  obtain ⟨δ,hδ,hδc⟩ := hcut (SA sv) hsvβ
  obtain ⟨δ0,hδ0,hδ0c⟩ := hcut (SA sp) (hspsv.le.trans hsvβ)
  have hfin (γ δ : unitInterval) (h : X.part 0 γ=Y.part 0 δ) : X.run γ=Y.run δ := by
    have h' := congrArg Curve.finish h
    rwa [N1_1J.part_finish,N1_1J.part_finish] at h'
  have hrunA (x : ℝ≥0) : X.run (SA ⟨cl a' x,cl_mem a' x⟩)=F (pt (a.η (t+x))) := by
    rw [hSrun]
    change (F ∘ a.zipChart t) (a'.path.run (cl a' x))=_
    rw [run_cl_eq ha' (clock_raw_pos_alive ha' haW' ha0' (by rw [haTop']; exact ENNReal.zero_lt_top))]
    change F (a.zipChart t (pt (a'.η x)))=_
    rw [hTipA]
  have hrunB (x : ℝ≥0) : Y.run (SB ⟨cl b' x,cl_mem b' x⟩)=G' (pt (b.η (u+x))) := by
    rw [hTrun]
    change (G' ∘ b.zipChart u) (b'.path.run (cl b' x))=_
    rw [run_cl_eq hb' (clock_raw_pos_alive hb' hbW' hb0' (by rw [hbTop']; exact ENNReal.zero_lt_top))]
    change G' (b.zipChart u (pt (b'.η x)))=_
    rw [hTipB]
  have htp : t+p'=P := add_tsub_cancel_of_le htI.2
  have huq : u+q'=Q := add_tsub_cancel_of_le (hφm htI).2
  have hPQ : F (pt (a.η P))=G' (pt (b.η Q)) := by
    have hPm : P∈Ioc P0 P := ⟨hP0t.trans_le htI.2,le_rfl⟩
    have h := (hPhysical _ ⟨hRet P hPm,ha.2.1 _ (by rw [haTop]; exact le_top)⟩).2.2
    rwa [hMatch P hPm,hφP] at h
  have hδ0q : δ0=SB sq := by
    apply Subtype.ext
    apply hYs δ0.2 (SB sq).2
    rw [←hfin _ _ hδ0c,hrunA,hrunB,htp,huq,hPQ]
  have hε0 : (0:ℝ)<SB ε := by
    have h := hTm (show (0:unitInterval)<ε from (cl_mem b' q').1.trans_lt he₁)
    rw [hT0] at h; exact h
  have hqδ : (SB sq:ℝ)<δ := by
    rw [←hδ0q,hδ0,hδ]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hspsv hα0) hε0
  have hδε : (δ:ℝ)≤SB ε := by
    rw [hδ]
    exact mul_le_of_le_one_right hε0.le ((div_le_one hα0).2 hsvβ)
  obtain ⟨σ,hσ⟩ := hTs δ
  have hσq : sq<σ := hTm.lt_iff_lt.mp (show SB sq<SB σ by rw [hσ]; exact hqδ)
  have hσε : σ≤ε := hTm.le_iff_le.mp (show SB σ≤SB ε by rw [hσ]; exact hδε)
  obtain ⟨w,-,hwc,-⟩ := exists_alive_time_of_run hb' hbW' hb0'
    (show 0<b'.life by rw [hbTop']; exact ENNReal.zero_lt_top)
    (show (σ:ℝ)∈Ico (0:ℝ) 1 from ⟨σ.2.1,by
      refine lt_of_le_of_ne σ.2.2 fun h=>?_
      have hε1 : (ε:ℝ)=1 := le_antisymm ε.2.2 (h ▸ hσε)
      have hσ1 : σ=ε := Subtype.ext (h.trans hε1.symm)
      have hr1 : (SA sv:ℝ)/SA β<1 := by
        rw [div_lt_one hα0]
        exact hSm (show sv<β from hvb)
      have : (δ:ℝ)<SB ε := by
        rw [hδ]
        exact mul_lt_of_lt_one_right hε0 hr1
      rw [←hσ,hσ1] at this
      exact lt_irrefl _ this⟩)
  have hσw : σ=⟨cl b' w,cl_mem b' w⟩ := Subtype.ext hwc.symm
  have hqw : q'<w := by
    by_contra! h
    have h' : cl b' w≤cl b' q' := cl_mono b' h
    rw [hwc] at h'
    exact (not_lt.2 h') hσq
  have hPP : P<t+v := htp ▸ add_lt_add_right hpv t
  have hQQ : Q<u+w := huq ▸ add_lt_add_right hqw u
  have hEnd : F (pt (a.η (t+v)))=G' (pt (b.η (u+w))) := by
    rw [←hrunA,←hrunB,←hσw,hσ]
    exact hfin _ _ hδc
  have hArc : (a'.path.part 0 (cl a' v)).map (F ∘ a.zipChart t)=
      (b'.path.part 0 (cl b' w)).map (G' ∘ b.zipChart u) := by
    have h1 := hSpart sv
    have h2 := hTpart σ
    rw [hσ,←hwc] at h2
    exact h1.trans (hδc.trans h2.symm)
  have hImage (c : Stage) (hc : c.generated) (hcW : Continuous c.W) (hc0 : c.W 0=0)
      (hcTop : c.life=⊤) (hcS : N2_8.SimpleStage c) (z : ℝ≥0) (R : SphereMap)
      (hR : ContinuousOn R c.path.trace) :
      ((c.path.part 0 (cl c z)).map R).trace=R '' (pt '' c.track z) := by
    have hsub : (c.path.part 0 (cl c z)).trace⊆c.path.trace := by
      rw [N15_1.trace_part _ le_rfl (cl_mem c z).1 (cl_mem c z).2]
      exact image_mono (Icc_subset_Icc_right (cl_mem c z).2)
    rw [N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (hR.mono hsub),
      capacity_prefix_trace hc hcW hc0 hcTop hcS]
  have hTail : F '' (pt '' (a.η '' Icc t (t+v)))=G' '' (pt '' (b.η '' Icc u (u+w))) := by
    have hshift (c : Stage) (c' : Stage) (t z : ℝ≥0) (R : SphereMap)
        (hTip : ∀ x : ℝ≥0,c.zipChart t (pt (c'.η x))=pt (c.η (t+x))) :
        (R ∘ c.zipChart t) '' (pt '' c'.track z)=R '' (pt '' (c.η '' Icc t (t+z))) := by
      ext y
      constructor
      · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
        refine ⟨_,⟨_,⟨t+x,⟨le_self_add,add_le_add_right hx.2 t⟩,rfl⟩,rfl⟩,?_⟩
        change R _=R (c.zipChart t _)
        rw [hTip]
      · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
        have hxt : t+(x-t)=x := add_tsub_cancel_of_le hx.1
        refine ⟨_,⟨_,⟨x-t,⟨by positivity,?_⟩,rfl⟩,rfl⟩,?_⟩
        · exact tsub_le_iff_left.2 hx.2
        · change R (c.zipChart t _)=R _
          rw [hTip,hxt]
    have h := congrArg Curve.trace hArc
    rw [hImage a' ha' haW' ha0' haTop' haS' v _ hCompA,
      hImage b' hb' hbW' hb0' hbTop' hbS' w _ hCompB,
      hshift a a' t v F hTipA,hshift b b' u w G' hTipB] at h
    exact h
  have hHead : F '' (pt '' (a.η '' Icc P0 t))=G' '' (pt '' (b.η '' Icc (φ P0) u)) := by
    have hτ (τ : ℝ≥0) (h : τ∈Icc P0 t) : F (pt (a.η τ))=G' (pt (b.η (φ τ))) := by
      rcases h.1.eq_or_lt with h0 | h0
      · rw [←h0]; exact hStart
      have hτP := hUp τ ⟨h0,h.2⟩
      have h' := (hPhysical _ ⟨hRet τ hτP,ha.2.1 _ (by rw [haTop]; exact le_top)⟩).2.2
      rwa [hMatch τ hτP] at h'
    ext y
    constructor
    · rintro ⟨_,⟨_,⟨τ,h,rfl⟩,rfl⟩,rfl⟩
      have hτI : τ∈Icc P0 P := ⟨h.1,h.2.trans htI.2⟩
      exact ⟨_,⟨_,⟨φ τ,⟨(hφm hτI).1,hφ.monotoneOn hτI htI h.2⟩,rfl⟩,rfl⟩,(hτ τ h).symm⟩
    · rintro ⟨_,⟨_,⟨σ',h,rfl⟩,rfl⟩,rfl⟩
      obtain ⟨τ,hτI,he⟩ := hφs ⟨h.1,h.2.trans (hφm htI).2⟩
      have hτt : τ≤t := by
        by_contra! hn
        exact h.2.not_gt (he ▸ hφ htI hτI hn)
      exact ⟨_,⟨_,⟨τ,⟨hτI.1,hτt⟩,rfl⟩,rfl⟩,he ▸ hτ τ ⟨hτI.1,hτt⟩⟩
  have hSet : F '' (pt '' (a.η '' Icc P0 (t+v)))=G' '' (pt '' (b.η '' Icc (φ P0) (u+w))) := by
    rw [←Icc_union_Icc_eq_Icc hP0t.le (le_self_add : t≤t+v),
      ←Icc_union_Icc_eq_Icc hP0u.le (le_self_add : u≤u+w)]
    simp only [image_union,hHead,hTail]
  refine ⟨t+v,u+w,hPP,hQQ,hEnd,?_⟩
  exact mapped_arc_eq ha hb haW hbW ha0 hb0 haTop hbTop haS hbS haSimple hbSimple
    (hFc.mono hA) (hFi.mono hA) (hGc.mono hB) (hGi.mono hB)
    (hP0t.trans (htI.2.trans_lt hPP)) ((hφm hP0I).2.trans_lt hQQ) hSet hStart hEnd

end IGBlueprint.Lib.N79_1
