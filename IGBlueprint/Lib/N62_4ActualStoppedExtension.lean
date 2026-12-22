import IGBlueprint.Lib.N62_4RestartSuffix
import IGBlueprint.Lib.N62_4CapacitySubprefix
import IGBlueprint.Lib.N62_4MatchedTrack
import IGBlueprint.Lib.N62_4NearLandingBall
import IGBlueprint.Lib.N62_4RetainedRestartPiece
import IGBlueprint.Lib.N62_4GroundedStoppedWindow
import IGBlueprint.Lib.N62_4RestartRetainedPair
import IGBlueprint.Lib.N62_4StoppedMarkClear
import IGBlueprint.Lib.N62_4StoppedExtension
import IGBlueprint.Lib.N62_4PrefixOrder
import IGBlueprint.Lib.N62_4ShiftedMatching
import IGBlueprint.Lib.N62_4OpeningPair

set_option autoImplicit false
noncomputable section
open Set Topology Filter MeasureTheory Metric Complex
open scoped NNReal ENNReal ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open N62_4ChartLaw StrongMarkov N4_6ClockAlive N4_6PrefixGeom
open QuantumZipper (H Hbar)

/-- Deterministic extension of a matched positive prefix whose last real
contact is positive, using the actual two stopped samples on the full
uniform chart carrier. -/
theorem actual_stopped_prefix_extend {k : ℝ} {a b : Stage}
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
    (haN : ¬a.path.trace.Subsingleton) (hbN : ¬b.path.trace.Subsingleton)
    {p q : ℝ} (hp : p∈Ioo (0:ℝ) 1) (hq : q∈Ioo (0:ℝ) 1)
    {P Q : ℝ≥0} {φ : ℝ≥0→ℝ≥0}
    (hφ : StrictMonoOn φ (Icc 0 P)) (hφm : MapsTo φ (Icc 0 P) (Icc 0 Q))
    (hφs : SurjOn φ (Icc 0 P) (Icc 0 Q)) (hφ0 : φ 0=0) (hφP : φ P=Q)
    (hpreA : (a.path.part 0 (cl a P)).map F=(a.path.map F).part 0 p)
    (hpreB : (b.path.part 0 (cl b Q)).map G'=(b.path.map G').part 0 q)
    (hRet : ∀ τ∈Icc 0 P,a.η τ∈O)
    (hMatch : ∀ τ∈Icc 0 P,T (a.η τ)=b.η (φ τ))
    {x : ℝ≥0} (hx : x∈Ioc 0 P) (hxReal : (a.η x).im=0)
    (hxLast : ∀ τ∈Ioc x P,(a.η τ).im≠0) :
    ∃ v w,p<v ∧ v≤1 ∧ q<w ∧ w≤1 ∧ (a.path.map F).part 0 v=(b.path.map G').part 0 w := by
  have hxL : (x:ℝ≥0∞)<a.life := by rw [haTop]; exact ENNReal.coe_lt_top
  obtain ⟨s,hxRec⟩ := haS.2.1 x hx.1 hxL hxReal
  have hxR : a.η x=((a.η x).re:ℂ) := Complex.ext rfl (by simp [hxReal])
  have hxO : ((a.η x).re:ℂ)∈O := hxR ▸ hRet x ⟨hx.1.le,hx.2⟩
  obtain ⟨B,hBo,hBx,hBO,hBank⟩ := hLocal _ hxO s hxRec.2.1
  obtain ⟨t,ht,d,R,hd,hR,htLand,hOld,hSpan,hRealBound,hClear,hRO⟩ :=
    exists_near_landing_ball ha haW ha0 haTop haS hx.1 hx.2 hxReal hxLast hBo
      (hxR.symm ▸ hBx) hBO hBank
  let u := φ t
  have htI : t∈Icc 0 P := ⟨ht.1.le,ht.2.trans hx.2⟩
  have hu0 : 0<u := by rw [←hφ0]; exact hφ ⟨le_rfl,by positivity⟩ htI ht.1
  have huL : (u:ℝ≥0∞)<b.life := by rw [hbTop]; exact ENNReal.coe_lt_top
  have htL : (t:ℝ≥0∞)<a.life := by rw [haTop]; exact ENNReal.coe_lt_top
  have hReal (τ : ℝ≥0) (hτ : τ∈Icc 0 P) :
      (a.η τ).im=0 ↔ (b.η (φ τ)).im=0 := by rw [←hMatch τ hτ]; exact (hTR _ (hRet τ hτ)).symm
  have htReal := htLand.2.1.1
  have htR : a.η t=((a.η t).re:ℂ) := Complex.ext rfl (by simp [htReal])
  have htRO : ((a.η t).re:ℂ)∈O := htR ▸ hRet t htI
  have huReal := (hReal t htI).mp htReal
  have hTip : T ((a.η t).re:ℂ)=((b.η u).re:ℂ) := by
    rw [←htR,hMatch t htI]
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
  have huLand := matched_landing_of_capacity hbS hbTop hφ hφm hφs hφ0 hReal htI.2 htLand huBank huMark huCum.symm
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
      hOld' hRealBound hRO (fun v hv=>hRet _ ⟨by positivity,hShift v hv.2⟩)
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
  have hRefEq (τ : ℝ≥0) (hτ : τ∈Icc 0 P) : F (pt (a.η τ))=G' (pt (b.η (φ τ))) := by
    rw [←hMatch τ hτ]
    exact (hPhysical _ ⟨hRet τ hτ,ha.2.1 _ (by rw [haTop]; exact le_top)⟩).2.2
  obtain ⟨hφtm,hφts,hPre⟩ := matched_capacity_subprefix ha hb haW hbW ha0 hb0
    haTop hbTop haS hbS haSimple hbSimple (hFc.mono hA) (hFi.mono hA) (hGc.mono hB) (hGi.mono hB)
    hφ hφm hφs hφ0 hRefEq ⟨ht.1,htI.2⟩
  have hTrack : T '' a.track t=b.track u :=
    matched_physical_track hφtm hφts (fun τ hτ=>hMatch τ ⟨hτ.1,hτ.2.trans htI.2⟩)
  have hTrackO : a.track t⊆O := by rintro _ ⟨τ,hτ,rfl⟩; exact hRet τ ⟨hτ.1,hτ.2.trans htI.2⟩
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
    grounded_stopped_window ha hb haW ha0 hbW hb0 ht.1 hu0 htL huL
      htLand.2.1 huLand.2.1 hK hKc hK0 hKfull hKs hO hTd hTi hTH (fun z hz=>(hTR z hz).2)
      hTrack hTrackO hKO hTip hNear hθ hθR hField
  let ψ := fun v : ℝ≥0=>φ (t+v)-u
  obtain ⟨hψm,hψs,hψ0,hψPos,hψBack⟩ := shifted_capacity_matching hφ hφm hφs hφP htI.2
  have hMatch' (v : ℝ≥0) (hv : v∈Icc 0 p') : T (a.η (t+v))=b.η (u+ψ v) := by
    rw [hψBack v hv]
    exact hMatch _ ⟨by positivity,hShift v hv.2⟩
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
    have hAO : ((a.η (t+v)).re:ℂ)∈O := hAreal ▸ hRet _ ⟨by positivity,hShift v hv.2⟩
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
  obtain ⟨s₁,hs₁,hPreA,hSuffixA,hCompA,hInjA,hPointA,hZMapA⟩ :=
    restart_suffix_map ha ha' haW haW' ha0 ha0' haTop haTop' haS haSimple ha'Simple ht.1
      hTipA hFutureA hK₁ hA hFc hFi haN
  obtain ⟨s₂,hs₂,hPreB,hSuffixB,hCompB,hInjB,hPointB,hZMapB⟩ :=
    restart_suffix_map hb hb' hbW hbW' hb0 hb0' hbTop hbTop' hbS hbSimple hb'Simple hu0
      hTipB hFutureB hK₂ hB hGc hGi hbN
  have hCSimple := mapped_simple_on_trace haSimple (hFc.mono hA) (hFi.mono hA)
  have hDSimple := mapped_simple_on_trace hbSimple (hGc.mono hB) (hGi.mono hB)
  have hpre : (a.path.map F).part 0 s₁=(b.path.map G').part 0 s₂ := by rw [←hPreA,←hPreB,hPre]
  obtain ⟨hsp,hEndA⟩ := mapped_prefix_order ha haW ha0 haTop haS (hFc.mono hA) (hFi.mono hA)
    hCSimple htI.2 (Ioo_subset_Icc_self hs₁) (Ioo_subset_Icc_self hp) hPreA hpreA
  obtain ⟨hsq,hEndB⟩ := mapped_prefix_order hb hbW hb0 hbTop hbS (hGc.mono hB) (hGi.mono hB)
    hDSimple (hφm htI).2 (Ioo_subset_Icc_self hs₂) (Ioo_subset_Icc_self hq) hPreB hpreB
  let A := closure half∩(a.zipChart t)⁻¹' K₁
  let B' := closure half∩(b.zipChart u)⁻¹' K₂
  obtain ⟨hAcomp,hAcont⟩ := compact_composed_window hK₁ hFc (N4_6PostPhys.zipChart_geom ha haW ha0 ht.1 htL).1
  obtain ⟨hBcomp,hBcont⟩ := compact_composed_window hK₂ hGc (N4_6PostPhys.zipChart_geom hb hbW hb0 hu0 huL).1
  have hAR : a'.path.trace⊆A := fun z hz=>⟨N4_1.trace_path_subset ha' hz,hZMapA hz⟩
  have hBR : b'.path.trace⊆B' := fun z hz=>⟨N4_1.trace_path_subset hb' hz,hZMapB hz⟩
  have hPhys' (z : ℂ) (hz : z∈U∩Hbar) :
      pt z∈A ∧ pt (L z)∈B' ∧ (F ∘ a.zipChart t) (pt z)=(G' ∘ b.zipChart u) (pt (L z)) := by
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
  have hpTip : (F ∘ a.zipChart t) (a'.path.run (cl a' p'))=(a.path.map F).run p := by
    rw [hEndA,run_cl_eq ha' (clock_raw_pos_alive ha' haW' ha0' (by rw [haTop']; exact ENNReal.zero_lt_top))]
    change F (a.zipChart t (pt (a'.η p')))=F (pt (a.η P))
    rw [hTipA,add_tsub_cancel_of_le htI.2]
  have hqTip : (G' ∘ b.zipChart u) (b'.path.run (cl b' q'))=(b.path.map G').run q := by
    rw [hEndB,run_cl_eq hb' (clock_raw_pos_alive hb' hbW' hb0' (by rw [hbTop']; exact ENNReal.zero_lt_top))]
    change G' (b.zipChart u (pt (b'.η q')))=G' (pt (b.η Q))
    rw [hTipB,add_tsub_cancel_of_le (hφm htI).2]
  exact stopped_buffered_extension hK hKc hK0 hKfull hKs hU hKU hLd hLi hL0 hLp hLs hLH hLift
    hReadyA hReadyB hMarkA hMarkB hGround hActive hCSimple hDSimple hTipA0 hTipB0
    (N4_1.trace_path_subset ha') (N4_1.trace_path_subset hb') hOpen (hTest _ hEA) (hTest _ hEB) hCode
    hAcomp hBcomp hAcont hBcont hAR hBR hInjA hInjB ha'N hb'N hPhys' hs₁ hs₂
    ⟨hsp,hp.2⟩ ⟨hsq,hq.2⟩ hpre hSuffixA hSuffixB
    ⟨(cl_mem a' p').1,cl_lt_one ha' haS' (clock_raw_pos_alive ha' haW' ha0' (by rw [haTop']; exact ENNReal.zero_lt_top))
      (by rw [haTop']; exact ENNReal.coe_lt_top)⟩
    ⟨(cl_mem b' q').1,cl_lt_one hb' hbS' (clock_raw_pos_alive hb' hbW' hb0' (by rw [hbTop']; exact ENNReal.zero_lt_top))
      (by rw [hbTop']; exact ENNReal.coe_lt_top)⟩ hpTip hqTip hAret hBret

end IGBlueprint.Lib.N62_4
