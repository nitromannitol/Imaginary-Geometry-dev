import IGBlueprint.Lib.N62_4ActualStoppedExtension
import IGBlueprint.Lib.N62_4InitialExtension
import IGBlueprint.Lib.N62_4PrefixClose

set_option autoImplicit false
noncomputable section
open Set Topology Filter MeasureTheory Metric Complex
open scoped NNReal ENNReal ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open N62_4ChartLaw StrongMarkov N4_6ClockAlive N4_6PrefixGeom
open QuantumZipper (H Hbar)

/-- The common physical comparison extends every common proper prefix of
the two fixed actual simple probes, and therefore their whole reference
curves coincide. -/
theorem actual_probe_pair_agreement {k : ℝ} {a b : Stage}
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
    {O : Set ℂ} (hO : IsOpen O) (hO0 : (0:ℂ)∈O) (hOs : MapsTo conj O O) {T : ℂ→ℂ} (hTd : DifferentiableOn ℂ T O)
    (hTi : InjOn T O) (hT0 : T 0=0) (hTp : 0<deriv T 0)
    (hTs : ∀ z∈O,T (conj z)=conj (T z)) (hTH : MapsTo T (O∩H) H)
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
    (hEA : (w₁,(a.path,h₁))∈C) (hEB : (w₂,(b.path,h₂))∈C)
    (hOpen : openingWord w₁=openingWord w₂)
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
    (haN : ¬a.path.trace.Subsingleton) (hbN : ¬b.path.trace.Subsingleton)
    (hPhysicalMatch : ∀ z w : ℂ,pt z∈a.path.trace → pt w∈b.path.trace →
      F (pt z)=G' (pt w) → z∈O ∧ T z=w)
    (hFinish : F pole=G' pole)
    : a.path.map F=b.path.map G' := by
  let c := a.path.map F
  let d := b.path.map G'
  let A := N17_2Chart.comp F a.path.rep hFc (fun z=>hA (N17_2Chart.rep_mem_trace a.path z))
  let B := N17_2Chart.comp G' b.path.rep hGc (fun z=>hB (N17_2Chart.rep_mem_trace b.path z))
  have hc : c.Simple := mapped_simple_on_trace haSimple (hFc.mono hA) (hFi.mono hA)
  have hd : d.Simple := mapped_simple_on_trace hbSimple (hGc.mono hB) (hGi.mono hB)
  have haLife : 0<a.life := by rw [haTop]; exact ENNReal.zero_lt_top
  have hbLife : 0<b.life := by rw [hbTop]; exact ENNReal.zero_lt_top
  have hLa := clock_raw_pos_alive ha haW ha0 haLife
  have hLb := clock_raw_pos_alive hb hbW hb0 hbLife
  have hcl0a : cl a 0=0 := by unfold cl; simp only [NNReal.coe_zero,zero_div]; exact phr_zero hLa
  have hcl0b : cl b 0=0 := by unfold cl; simp only [NNReal.coe_zero,zero_div]; exact phr_zero hLb
  have haStart : a.path.start=pt 0 := by
    change a.path.run 0=pt 0
    have hRun := run_cl_eq ha hLa 0
    rw [hcl0a,ha.1.1] at hRun
    exact hRun
  have hbStart : b.path.start=pt 0 := by
    change b.path.run 0=pt 0
    have hRun := run_cl_eq hb hLb 0
    rw [hcl0b,hb.1.1] at hRun
    exact hRun
  have hcStart : c.start=d.start := by
    rw [show c.start=F a.path.start from (N59_2.map_endpoints (hFc.mono hA)).1,
      show d.start=G' b.path.start from (N59_2.map_endpoints (hGc.mono hB)).1,haStart,hbStart]
    simpa [hT0] using (hPhysical 0 ⟨hO0,by simp [Hbar]⟩).2.2
  have hcFinish : c.finish=d.finish := by
    rw [show c.finish=F a.path.finish from (N59_2.map_endpoints (hFc.mono hA)).2,
      show d.finish=G' b.path.finish from (N59_2.map_endpoints (hGc.mono hB)).2,
      finish_eq_endpoint ha,finish_eq_endpoint hb,Stage.endPoint,if_pos haTop,Stage.endPoint,if_pos hbTop]
    exact hFinish
  obtain ⟨hAs,hAc,hAsurj,hA0,hA1,hArun,hApart⟩ := N5_4.mapped_prefix_clock hK₁ hA hFc hFi haN
  obtain ⟨hBs,hBc,hBsurj,hB0,hB1,hBrun,hBpart⟩ := N5_4.mapped_prefix_clock hK₂ hB hGc hGi hbN
  have hParamA {t : ℝ≥0} {p : ℝ} (hp : p∈Icc 0 1)
      (he : (a.path.part 0 (cl a t)).map F=c.part 0 p) :
      (N4_3Rep.Phi A ⟨cl a t,cl_mem a t⟩:ℝ)=p := by
    have hh := hApart ⟨cl a t,cl_mem a t⟩
    rw [he] at hh
    have h := congrArg Curve.finish hh
    rw [N1_1J.part_finish,N1_1J.part_finish] at h
    exact (hc hp (N4_3Rep.Phi A ⟨cl a t,cl_mem a t⟩).2 h).symm
  have hParamB {t : ℝ≥0} {p : ℝ} (hp : p∈Icc 0 1)
      (he : (b.path.part 0 (cl b t)).map G'=d.part 0 p) :
      (N4_3Rep.Phi B ⟨cl b t,cl_mem b t⟩:ℝ)=p := by
    have hh := hBpart ⟨cl b t,cl_mem b t⟩
    rw [he] at hh
    have h := congrArg Curve.finish hh
    rw [N1_1J.part_finish,N1_1J.part_finish] at h
    exact (hd hp (N4_3Rep.Phi B ⟨cl b t,cl_mem b t⟩).2 h).symm
  have hInitial {t u : ℝ≥0} {φ : ℝ≥0→ℝ≥0}
      (hφs : SurjOn φ (Icc 0 t) (Icc 0 u))
      (hMatch : ∀ τ∈Icc 0 t,T (a.η τ)=b.η (φ τ))
      (hRet : a.η '' Icc 0 t⊆O) (hInterior : ∀ τ∈Ioc 0 t,0<(a.η τ).im) :=
    initial_buffered_extension ha hb haW hbW ha0 hb0 haTop hbTop haS hbS haSimple hbSimple hw₁ hw₂
      hO hOs hTd hTi hT0 hTp hTs hTH hTR hθ (hθR 0 (by simpa using hO0)) hField
      hOpen (hTest _ hEA) (hTest _ hEB) hCode hK₁ hK₂ hA hB hFc hFi hGc hGi hPhysical
      hφs hMatch hRet hInterior
  have hStart : ∃ p∈Ioo (0:ℝ) 1,∃ q∈Ioo (0:ℝ) 1,c.part 0 p=d.part 0 q := by
    have hs : SurjOn (fun _ : ℝ≥0=>(0:ℝ≥0)) (Icc 0 0) (Icc 0 0) :=
      fun v hv=>⟨0,⟨le_rfl,le_rfl⟩,le_antisymm hv.1 hv.2⟩
    have he (τ : ℝ≥0) (hτ : τ∈Icc 0 0) : T (a.η τ)=b.η 0 := by
      have hτ0 : τ=0 := le_antisymm hτ.2 hτ.1
      rw [hτ0,ha.1.1,hb.1.1,hT0]
    have hRet0 : a.η '' Icc 0 0⊆O := by
      rintro _ ⟨v,hv,rfl⟩
      rw [le_antisymm hv.2 hv.1,ha.1.1]
      exact hO0
    have hInt (τ : ℝ≥0) (hτ : τ∈Ioc 0 0) : 0<(a.η τ).im := False.elim (hτ.1.not_ge hτ.2)
    obtain ⟨p,hp,q,hq,heq⟩ := hInitial hs he hRet0 hInt
    have hAz : (⟨cl a 0,cl_mem a 0⟩:unitInterval)=0 := Subtype.ext hcl0a
    have hBz : (⟨cl b 0,cl_mem b 0⟩:unitInterval)=0 := Subtype.ext hcl0b
    change p∈Ioo (N4_3Rep.Phi A ⟨cl a 0,cl_mem a 0⟩:ℝ) 1 at hp
    change q∈Ioo (N4_3Rep.Phi B ⟨cl b 0,cl_mem b 0⟩:ℝ) 1 at hq
    rw [hAz,hA0] at hp
    rw [hBz,hB0] at hq
    exact ⟨p,hp,q,hq,heq⟩
  apply eq_of_longer_common_prefix hc hd hcStart hcFinish hStart
  intro p hp q hq hpre
  obtain ⟨P,Q,hP,hQ,φ,hφ,hφm,hφs,hφ0,hφP,hpreA,hpreB,hEqual⟩ :=
    matched_capacity_prefix ha hb haW hbW ha0 hb0 haTop hbTop haS hbS
      hK₁ hK₂ hA hB hFc hGc hFi hGi haN hbN hp hq hpre
  have hTips (τ : ℝ≥0) (hτ : τ∈Icc 0 P) : a.η τ∈O ∧ T (a.η τ)=b.η (φ τ) := by
    apply hPhysicalMatch
    · rw [←run_cl_eq ha hLa τ]
      exact ⟨cl a τ,cl_mem a τ,rfl⟩
    · rw [←run_cl_eq hb hLb (φ τ)]
      exact ⟨cl b (φ τ),cl_mem b (φ τ),rfl⟩
    · exact hEqual τ hτ
  have hRet : ∀ τ∈Icc 0 P,a.η τ∈O := fun τ hτ=>(hTips τ hτ).1
  have hMatch : ∀ τ∈Icc 0 P,T (a.η τ)=b.η (φ τ) := fun τ hτ=>(hTips τ hτ).2
  obtain ⟨x,hx,hReal,hLast⟩ := exists_last_real ha (t:=P)
  rcases eq_or_lt_of_le hx.1 with he|hxPos
  · have hInterior (τ : ℝ≥0) (hτ : τ∈Ioc 0 P) : 0<(a.η τ).im := by
      have h := ha.2.1 τ (by rw [haTop]; exact le_top)
      exact lt_of_le_of_ne h (Ne.symm (hLast τ (he ▸ hτ)))
    obtain ⟨v,hv,w,hw,heq⟩ := hInitial hφs hMatch (fun z ⟨τ,hτ,he'⟩=>he' ▸ hRet τ hτ) hInterior
    change v∈Ioo (N4_3Rep.Phi A ⟨cl a P,cl_mem a P⟩:ℝ) 1 at hv
    change w∈Ioo (N4_3Rep.Phi B ⟨cl b Q,cl_mem b Q⟩:ℝ) 1 at hw
    rw [hParamA (Ioo_subset_Icc_self hp) hpreA] at hv
    rw [hParamB (Ioo_subset_Icc_self hq) hpreB] at hw
    exact ⟨v,w,hv.1,hv.2.le,hw.1,hw.2.le,heq⟩
  · exact actual_stopped_prefix_extend ha hb haW hbW ha0 hb0 haTop hbTop haS hbS haSimple hbSimple
      hw₁ hw₂ hCarrierA hCarrierB hForceA hForceB hO hTd hTi hTH hTR hOrd hTside hθ hθR
      hField hNoMark hCumulative hLocal hReady hTest hCode hK₁ hK₂ hA hB hFc hFi hGc hGi
      hPhysical haN hbN hp hq hφ hφm hφs hφ0 hφP hpreA hpreB hRet hMatch ⟨hxPos,hx.2⟩ hReal hLast

end IGBlueprint.Lib.N62_4
