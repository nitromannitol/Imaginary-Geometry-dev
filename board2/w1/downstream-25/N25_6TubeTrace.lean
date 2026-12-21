import IGBlueprint.Lib.N25_6TubeClockSpec
import IGBlueprint.Lib.N25_6OpeningFirstHit
import IGBlueprint.Lib.N25_6EdgeRule

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 SW WinDet ChartPath GapPath ChartAC
open InteractingSLE QuantumZipper

def tubeTrace {o : Opening} (cfg : TubeClockConfig o) (r : Radial) (s : ℝ≥0) : ℂ :=
  o.inv (r.tip (tubeTauCh cfg s r))

/-- The safe inverse clock has its actual full interval image. -/
theorem tubeTauCh_interval {o : Opening} (cfg : TubeClockConfig o) (hz : 0<o.z.im)
    (r : Radial) (hTpos : 0<cfg.time r) :
    let S := tubeStopCap cfg r
    0<S ∧ tubeTauCh cfg 0 r=0 ∧ tubeTauCh cfg S r=cfg.time r ∧
    Continuous (fun s=>tubeTauCh cfg s r) ∧ StrictMonoOn (fun s=>tubeTauCh cfg s r) (Iic S) ∧
    ∀ s≤S,(fun v=>tubeTauCh cfg v r) '' Icc 0 s=Icc 0 (tubeTauCh cfg s r) := by
  intro S
  have hε := tubeEps_pos (B:=cfg.bound) hz
  have hεπ := tubeEps_lt_pi (B:=cfg.bound) hz
  have hw := (continuous_wSafe o r).comp continuous_real_toNNReal
  have hT : 0≤(cfg.time r:ℝ) := (cfg.time r).2
  have huc : ContinuousOn (tubeClockM cfg r) (Icc 0 (cfg.time r:ℝ)) := fun v hv=>
    (hasDerivWithinAt_up hw hε hεπ hT hv).continuousWithinAt
  have hum : StrictMonoOn (tubeClockM cfg r) (Icc 0 (cfg.time r:ℝ)) :=
    (up_strictMonoOn (A0:=o.z.im) (y0:=o.pivot) hw hε hεπ hz).mono Icc_subset_Ici_self
  have hpos := hum (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) (NNReal.coe_pos.2 hTpos)
  rw [show tubeClockM cfg r 0=0 from up_zero] at hpos
  have hS : 0<S := Real.toNNReal_pos.2 hpos
  have hτS := (tubeTauCh_eq_time_iff cfg hz S r).2 le_rfl
  have hτ0 : tubeTauCh cfg 0 r=0 := by
    have he := tubeClockM_tauCh cfg hz r 0
    by_contra! hn
    have ht : 0<tubeTauCh cfg 0 r := bot_lt_iff_ne_bot.2 hn
    have h := hum (left_mem_Icc.2 hT) ⟨(tubeTauCh cfg 0 r).2,NNReal.coe_le_coe.2 (tubeTauCh_le_time cfg 0 r)⟩
      (NNReal.coe_pos.2 ht)
    rw [show tubeClockM cfg r 0=0 from up_zero,he,min_eq_left bot_le,NNReal.coe_zero] at h
    exact (lt_irrefl _ h)
  have hτc : Continuous (fun s=>tubeTauCh cfg s r) := by
    unfold tubeTauCh
    exact continuous_real_toNNReal.comp (continuous_const.max (continuous_const.min
      ((continuous_invClock hT huc hum up_zero).comp NNReal.continuous_coe)))
  have hτstrict : StrictMonoOn (fun s=>tubeTauCh cfg s r) (Iic S) := by
    intro s hs t ht hst
    by_contra! hle
    have h := hum.monotoneOn
      ⟨(tubeTauCh cfg t r).2,NNReal.coe_le_coe.2 (tubeTauCh_le_time cfg t r)⟩
      ⟨(tubeTauCh cfg s r).2,NNReal.coe_le_coe.2 (tubeTauCh_le_time cfg s r)⟩
      (NNReal.coe_le_coe.2 hle)
    rw [tubeClockM_tauCh cfg hz r t,tubeClockM_tauCh cfg hz r s,min_eq_left ht,min_eq_left hs] at h
    exact hst.not_ge (NNReal.coe_le_coe.1 h)
  refine ⟨hS,hτ0,hτS,hτc,hτstrict,fun s hs=>?_⟩
  rw [hτc.continuousOn.image_Icc_of_monotoneOn bot_le
    (hτstrict.monotoneOn.mono (fun u hu=>hu.2.trans hs)),hτ0]

/-- The generating trace in the actual arbitrary cap chart is exactly
the physical tip composed with the inverse capacity clock. -/
theorem tube_generating_trace {o : Opening} {N : Nest} (hu : o.usable N)
    {R δ M : ℝ} (hR : 0<R) (hδ : 0<δ) (hM : 0<M)
    (hKball : closure (points N.inner.inside)⊆closedBall (0:ℂ) R)
    (hKconn : IsPreconnected (H\closure (points N.inner.inside)))
    (hTarget : o.z∉closure (points N.inner.inside))
    (hBounds : ∀ (W : ℝ→ℝ) (s : ℝ),Continuous W→W 0=0→0≤s→
      fwdHull W s⊆closure (points N.inner.inside)∩H→
      δ≤(fwdMap W s o.z).im∧‖fwdMap W s o.z‖≤M)
    (cfg : TubeClockConfig o) (hcfg : cfg.bound=(M+12*R)/δ+1)
    {r : Radial} (hVal : r.valid) (hLife : r.life=⊤)
    (hWc : Continuous r.W) (hVc : ∀ i,Continuous (r.V i)) (hW0 : r.W 0=o.a.w)
    (hTip : Continuous r.tip) (hTip0 : r.tip 0=o.f 0)
    (hTpos : 0<cfg.time r)
    (hTrace : ∀ t≤cfg.time r,o.inv (r.tip t)∈closure (points N.inner.inside)∧
      o.f (o.inv (r.tip t))=r.tip t)
    (hBefore : ∀ t<cfg.time r,pt (o.inv (r.tip t))∉N.inner.edge.trace)
    (hHit : pt (o.inv (r.tip (cfg.time r)))∈N.inner.edge.trace) :
    let W := fun s : ℝ≥0=>tubeDrvM cfg r s
    let S := tubeStopCap cfg r
    0<S ∧ IsGeneratingTrace W (S:ℝ≥0∞) (tubeTrace cfg r) ∧
      (∀ s<S,pt (tubeTrace cfg r s)∉N.inner.edge.trace) ∧
      pt (tubeTrace cfg r S)∈N.inner.edge.trace := by
  intro W S
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  obtain ⟨hS,hτ0,hτS,hτc,hτstrict,hτrange⟩ := tubeTauCh_interval cfg hz r hTpos
  let ε := tubeEps o ((M+12*R)/δ+1)
  let w : ℝ→ℝ := fun s=>r.W s.toNNReal
  let θ := θp (o.a.w+o.pivot) ε o.pivot w
  let A := Ap o.z.im ε o.pivot w
  let C := Cp o.z.im ε o.pivot w
  let u := up o.z.im ε o.pivot w
  let Wc := chordDriver A C θ r.W u (cfg.time r:ℝ)
  obtain ⟨hY,hWin,hWc0,hStep⟩ := tube_chordal_window hR hδ hM hz hKball hKconn
    hTarget hBounds hVal hLife hWc hW0 (fun t ht=>(hTrace t ht).1)
  have hsafe := tube_safe_raw_driver cfg r hWc hVc hW0 hz (by simpa [hcfg] using hY)
  have hClock : tubeClockM cfg r=u := by simpa [hcfg] using hsafe.1
  have hDriver : tubeDrvM cfg r=Wc := by simpa [hcfg] using hsafe.2
  have hWpath : (fun s : ℝ=>W s.toNNReal)=Wc := by
    rw [←hDriver]
    exact tube_wpath cfg hz (r,0)
  obtain ⟨hf,hfmap,hleft,hright⟩ := opening_closed_specs o hz
  have hKupper := cap_closure_Hbar hu.2.1.1
  have htipH (t : ℝ≥0) (ht : t≤cfg.time r) : r.tip t∈closure D :=
    (hTrace t ht).2 ▸ hfmap (hKupper (hTrace t ht).1)
  have htipPole (t : ℝ≥0) (ht : t≤cfg.time r) : r.tip t≠o.poleImage :=
    (hTrace t ht).2 ▸ (hleft _ (hKupper (hTrace t ht).1)).1
  have h0 : tubeTrace cfg r 0=0 := by
    unfold tubeTrace
    rw [hτ0,hTip0,(hleft 0 (by simp [Hbar])).2]
  have hCont : ContinuousOn (tubeTrace cfg r) {t | (t:ℝ≥0∞)≤S} := by
    intro s hs
    have ht := tubeTauCh_le_time cfg s r
    have hi := (hright _ (htipH _ ht) (htipPole _ ht)).1
    exact (hi.comp (hTip.continuousAt.comp hτc.continuousAt)).continuousWithinAt
  refine ⟨hS,⟨h0,hCont,?_⟩,fun s hs=>hBefore _ (hτS ▸ hτstrict hs.le le_rfl hs),by
    unfold tubeTrace;rw [hτS];exact hHit⟩
  intro s hs
  have hs' := ENNReal.coe_lt_coe.1 hs
  let t := tubeTauCh cfg s r
  have ht := tubeTauCh_le_time cfg s r
  have hCap : u t=(s:ℝ) := by
    rw [←hClock]
    simpa [t,S,min_eq_left hs'.le] using tubeClockM_tauCh cfg hz r s
  have hChart := tube_fwdMap_chart hz hVal hLife hWc hW0 ht hWin
  have hDom : H\fwdHull Wc (s:ℝ)=H∩o.f ⁻¹' (r.dom t) := by
    rw [←hCap]
    ext z
    exact ⟨fun hz=>⟨hz.1,(hChart.1 z hz.1).2 hz.2⟩,
      fun hz=>⟨hz.1,(hChart.1 z hz.1).1 hz.2⟩⟩
  let Atrace := tubeTrace cfg r '' Icc 0 s
  have hAupper : Atrace⊆Hbar := by
    rintro z ⟨v,hv,rfl⟩
    exact hKupper (hTrace _ (tubeTauCh_le_time cfg v r)).1
  have hImage : o.f '' Atrace=r.trace t := by
    have he : EqOn (o.f∘tubeTrace cfg r) (r.tip∘fun v=>tubeTauCh cfg v r) (Icc 0 s) :=
      fun v hv=>(hTrace _ (tubeTauCh_le_time cfg v r)).2
    change o.f '' (tubeTrace cfg r '' Icc 0 s)=r.tip '' Icc 0 t
    rw [image_image,he.image_eq,←image_image,hτrange s hs'.le]
  have hbij := opening_full_disk o hz
  have hmaps : MapsTo o.f H D := hbij.2.mapsTo
  have hInv : MapsTo o.inv D H := by
    intro y hy
    obtain ⟨z,hz',rfl⟩ := hbij.2.surjOn hy
    rw [(hleft z hz'.le).2]
    exact hz'
  have hinvC : ContinuousOn o.inv D := by
    intro y hy
    obtain ⟨z,hz',rfl⟩ := hbij.2.surjOn hy
    exact (hright _ (subset_closure (hmaps hz')) (hleft z hz'.le).1).1.continuousWithinAt
  have hfInv : ∀ y∈D,o.f (o.inv y)=y := by
    intro y hy
    obtain ⟨z,hz',rfl⟩ := hbij.2.surjOn hy
    rw [(hleft z hz'.le).2]
  have hpre : H\Atrace=H∩o.f ⁻¹' (D\r.trace t) := by
    ext z
    constructor
    · rintro ⟨hz,hn⟩
      refine ⟨hz,hmaps hz,fun hm=>hn ?_⟩
      rw [←hImage] at hm
      obtain ⟨v,hv,he⟩ := hm
      have heq : v=z := by rw [←(hleft v (hAupper hv)).2,he,(hleft z hz.le).2]
      exact heq ▸ hv
    · rintro ⟨hz,hD,hn⟩
      exact ⟨hz,fun hm=>hn (hImage ▸ mem_image_of_mem o.f hm)⟩
  have hgen := hVal.2 t (by rw [hLife];exact ENNReal.coe_lt_top)
  have hcc : r.dom t=connectedComponentIn (D\r.trace t) 0 := hgen.2.2.2.2.2
  have h0D : (0:ℂ)∈D\r.trace t := hgen.2.2.2.1
  have hfz : o.f o.z=0 := by simp [Opening.f]
  have hcomp : connectedComponentIn (H\Atrace) o.z=H\fwdHull Wc (s:ℝ) := by
    rw [hpre,hDom,hcc]
    refine Subset.antisymm ?_ ?_
    · intro z hzComp
      have hQ := connectedComponentIn_subset _ _ hzComp
      refine ⟨hQ.1,?_⟩
      have hconn : IsPreconnected (o.f '' connectedComponentIn (H∩o.f ⁻¹' (D\r.trace t)) o.z) :=
        isPreconnected_connectedComponentIn.image _ (hbij.1.continuousOn.mono fun _ hy=>(connectedComponentIn_subset _ _ hy).1)
      have hsub : o.f '' connectedComponentIn (H∩o.f ⁻¹' (D\r.trace t)) o.z⊆D\r.trace t := by
        rintro _ ⟨v,hv,rfl⟩;exact (connectedComponentIn_subset _ _ hv).2
      have hzero : (0:ℂ)∈o.f '' connectedComponentIn (H∩o.f ⁻¹' (D\r.trace t)) o.z :=
        ⟨o.z,mem_connectedComponentIn ⟨hz,by rw [hfz];exact h0D⟩,hfz⟩
      exact hconn.subset_connectedComponentIn hzero hsub (mem_image_of_mem _ hzComp)
    · intro z hz'
      have hconn : IsPreconnected (o.inv '' connectedComponentIn (D\r.trace t) 0) :=
        isPreconnected_connectedComponentIn.image _ (hinvC.mono fun _ hy=>(connectedComponentIn_subset _ _ hy).1)
      have hsub : o.inv '' connectedComponentIn (D\r.trace t) 0⊆H∩o.f ⁻¹' (D\r.trace t) := by
        rintro _ ⟨v,hv,rfl⟩
        have hvD := (connectedComponentIn_subset _ _ hv).1
        exact ⟨hInv hvD,by rw [mem_preimage,hfInv v hvD];exact connectedComponentIn_subset _ _ hv⟩
      have h0 : o.z∈o.inv '' connectedComponentIn (D\r.trace t) 0 :=
        ⟨0,mem_connectedComponentIn h0D,by rw [←hfz,(hleft o.z hz.le).2]⟩
      exact hconn.subset_connectedComponentIn h0 hsub ⟨o.f z,hz'.2,(hleft z hz'.1.le).2⟩
  rw [hWpath]
  exact ⟨⟨o.z,by rw [hDom,hcc];exact ⟨hz,by rw [hfz];exact mem_connectedComponentIn h0D⟩,hcomp⟩,
    (isHPHull_fwdHull hWin.continuous_chordDriver s.2).not_isBounded_H_diff⟩

end IGBlueprint.Lib.N25_6
