import IGBlueprint.Lib.N29_2OpeningChoice
import IGBlueprint.Lib.N25_6ProperFiberTested
import IGBlueprint.Lib.N25_6ConditionalReadEq
import IGBlueprint.Lib.N25_6InwardGeometry
import IGBlueprint.Lib.N25_6Calibration
import IGBlueprint.Lib.N25_6SurvivorPath

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_1Pair N22_1 LQGMetric

/-- Exact first clause of the interior test, isolated for use on the
actual raw disk law of a marked proper restart. -/
def DiskInteriorTest (k : ℝ) :=
  ∀ a : CircleWord,∀ b C,∀ J,DiskSurvival k b C a J→
    ∀ (o : Opening) (N : Nest),o.a=a→ o.usable N→ o.tested N k (J.map (o.toWindow N k b C))

/-- Exact full absolute stopped raw law, supplied by the one entrance
construction and its already fixed disk kernel. -/
def FullRawRestart (p : Seed) (J : Measure (PlaneRay×PlaneField))
    (L : CircleWord→Measure DiskPair) :=
  ∀ τ : PlaneRay→ℝ,RecordStop (J.map Prod.fst) PlaneRay.absolute τ→
    let H := markedObservation τ
    SigmaFinite (J.map H) ∧
    ∃ K : Kernel MarkedHistory RawDiskPair,∃ _ : IsMarkovKernel K,
      Given J H (fun x=>absoluteDiskRead p (τ x.1) x) K ∧
      ∀ᵐ x∂J,K (H x)=(L (x.1.lifted p.ρ (τ x.1))).map
        (fun y : DiskPair=>(y.1,restrictField punctured y.2))

/-- Decode the sample code kernel on its continuous support. -/
theorem given_decode_plane_id {U : Window} {H : Type} [MeasurableSpace H]
    {P : Measure (PlaneRay×Fld U)} {A : PlaneRay×Fld U→H}
    (hc : ∀ᵐ x∂P,x.1∈planeCont)
    {K : Kernel H (PlaneCode×Fld U)} [IsMarkovKernel K] (hK : Given P A planeFieldCode K) :
    Given P A id (K.map planeFieldDecode) := by
  have h := N29_2.given_comp_output hK measurable_planeFieldDecode
  have h' := N20_0.given_kernel_congr h (ae_of_all _ fun z=>(Kernel.map_apply K measurable_planeFieldDecode z).symm)
  exact RMk.given_congr h' (ae_of_all _ fun _=>rfl) (hc.mono fun _ hx=>planeFieldDecode_code hx)

/-- The actual proper compact restart inherits the full interior test
from the same absolute intensity whose stopped raw laws are known.
One common marked disintegration works for all admissible openings. -/
theorem proper_interior_of_full_raw {U V A : Window} (hV : exitWindow V U)
    (hAU : A≤U) (hVA : V≤A) (p : Seed) (hp : p.good)
    {P : Measure (ExitPair U)} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x∂P,x.1∈planeCont ∧ x.1.admissibleTo (x.1.exitTime V))
    {J : Measure (PlaneRay×PlaneField)} [SigmaFinite J]
    (hJ : ∀ᵐ x∂J,x.1∈planeCont ∧ x.1.generated ∧ Tendsto (pt∘x.1.η) atTop (𝓝 pole))
    (hEq : Equivalent (P.map (fun x=>(x.1,InteractingSLE.GFF.restrictDist A x.2)))
      (J.map (fun x=>(x.1.exitRay V,InteractingSLE.GFF.restrictDist A x.2))))
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    (hSurv : ∀ a,a.legal→DiskSurvival p.q p.b p.C a (L a))
    (hRaw : FullRawRestart p J L) (hDisk : DiskInteriorTest p.q)
    {τ : PlaneRay→ℝ} (hτ : exitStop V P τ) :
    Conditional P (fun x=>(τ x.1,x.1.absolute (τ x.1))) id
      (fun y K=>∀ (o : Opening) (N : Nest),o.a=y.2.lifted p.ρ y.1→
        o.usable N→ o.unforced→MapsTo (localCoord (y.2.inv y.1)∘o.f)
          (closure (points N.outer.inside)) (points V)→
        o.tested N p.q (K.map (o.fromExit N p y.1))) := by
  let EP (x : ExitPair U) := (x.1,InteractingSLE.GFF.restrictDist A x.2)
  let EJ (x : PlaneRay×PlaneField) := (x.1.exitRay V,InteractingSLE.GFF.restrictDist A x.2)
  have hEP : Measurable EP := measurable_fst.prodMk ((InteractingSLE.GFF.measurable_restrictDist A).comp measurable_snd)
  have hEJ : AEMeasurable EJ J := (aemeasurable_exitRay measurable_fst (hJ.mono fun _ h=>h.1) V).prodMk
    ((InteractingSLE.GFF.measurable_restrictDist A).comp measurable_snd).aemeasurable
  have hClip : AEMeasurable (fun e : PlaneRay=>e.exitRay V) (J.map Prod.fst) :=
    aemeasurable_exitRay measurable_id ((ae_map_iff measurable_fst.aemeasurable measurableSet_planeCont).2
      (hJ.mono fun _ h=>h.1)) V
  have hPRay : (P.map EP).map Prod.fst=P.map Prod.fst := Measure.map_map measurable_fst hEP
  have hJRay : (J.map EJ).map Prod.fst=(J.map Prod.fst).map (fun e=>e.exitRay V) := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hEJ,
      AEMeasurable.map_map_of_aemeasurable hClip measurable_fst.aemeasurable]
    rfl
  have hRayEq : Equivalent ((J.map Prod.fst).map (fun e=>e.exitRay V)) (P.map Prod.fst) := by
    rw [←hPRay,←hJRay]
    exact ⟨hEq.2.map measurable_fst,hEq.1.map measurable_fst⟩
  obtain ⟨C,hC,hStop,hCP,hCJ⟩ := exists_common_marked_read hV (hP.mono fun _ h=>h.1)
    (hJ.mono fun _ h=>⟨h.1,h.2.1⟩) hRayEq hτ
  let τ' := fun e : PlaneRay=>τ (e.exitRay V)
  let HP : ExitPair U→MarkedHistory := fun x=>(τ x.1,x.1.absolute (τ x.1))
  let HJ := markedObservation τ'
  let CP (x : ExitPair U) := C (encodePlane x.1)
  let CJ (x : PlaneRay×PlaneField) := C (encodePlane (x.1.exitRay V))
  have hCPm : Measurable CP := hC.comp (measurable_encodePlane.comp measurable_fst)
  have hCJm : AEMeasurable CJ J := (hC.comp measurable_encodePlane).comp_aemeasurable
    (aemeasurable_exitRay measurable_fst (hJ.mono fun _ h=>h.1) V)
  obtain ⟨hFin,K,hK,hGiven,hKL⟩ := hRaw τ' hStop
  letI := hK
  letI : SigmaFinite (J.map HJ) := hFin
  have hHJcont : ∀ᵐ y∂J.map HJ,y.2∈planeCont := by
    apply (ae_map_iff hGiven.1 (measurableSet_planeCont.preimage measurable_snd)).2
    exact hJ.mono fun x hx=>⟨⟨hx.1.1.1.comp (continuous_const.min continuous_id),
      hx.1.1.2.comp (continuous_const.min continuous_id)⟩,hx.1.2.comp (continuous_const.min continuous_id)⟩
  have hCJlaw : J.map CJ=(J.map HJ).map historyCode := by
    rw [Measure.map_congr hCJ, AEMeasurable.map_map_of_aemeasurable measurable_historyCode.aemeasurable hGiven.1]
    rfl
  letI : SigmaFinite (J.map CJ) := hCJlaw.symm ▸ sigmaFinite_historyCode hHJcont
  have hEqObs : Equivalent (P.map CP) (J.map CJ) := by
    have hEP' : P.map CP=(P.map EP).map (C∘encodePlane∘Prod.fst) :=
      (Measure.map_map (hC.comp (measurable_encodePlane.comp measurable_fst)) hEP).symm
    have hEJ' : J.map CJ=(J.map EJ).map (C∘encodePlane∘Prod.fst) :=
      (AEMeasurable.map_map_of_aemeasurable (hC.comp (measurable_encodePlane.comp measurable_fst)).aemeasurable hEJ).symm
    rw [hEP',hEJ']
    exact ⟨hEq.1.map (hC.comp (measurable_encodePlane.comp measurable_fst)),
      hEq.2.map (hC.comp (measurable_encodePlane.comp measurable_fst))⟩
  obtain ⟨KP,hKP,KJ,hKJ,hGP,hGJ,hRet⟩ := exists_proper_fiber_pair (U:=U) (V:=V) (A:=A)
    (hJ.mono fun _ h=>h.1) hEq C hC
  letI := hKP
  letI := hKJ
  let KP' := KP.map (planeFieldDecode (U:=U))
  let KJ' := KJ.map (planeFieldDecode (U:=⊤))
  letI : IsMarkovKernel KP' := Kernel.IsMarkovKernel.map _ measurable_planeFieldDecode
  letI : IsMarkovKernel KJ' := Kernel.IsMarkovKernel.map _ measurable_planeFieldDecode
  have hGP' : Given P CP id KP' := given_decode_plane_id (hP.mono fun _ h=>h.1) hGP
  have hGJ' : Given J CJ id KJ' := given_decode_plane_id (hJ.mono fun _ h=>h.1) hGJ
  have hRecJ : historyDecode∘CJ=ᵐ[J]HJ := by
    filter_upwards [hCJ,ae_of_ae_map hGiven.1 hHJcont] with x hx hc
    rw [Function.comp_apply,show CJ x=historyCode (HJ x) from hx,historyDecode_code hc]
  let Kraw := K.comap historyDecode measurable_historyDecode
  have hRawGiven : Given J CJ (fun x=>absoluteDiskRead p (τ' x.1) x) Kraw :=
    given_relabel K hGiven measurable_historyCode measurable_historyDecode
      (show historyCode∘HJ =ᵐ[J] CJ from hCJ.mono fun _ h=>h.symm) hRecJ
  -- The remainder of the proof uses the fixed-record and full-sample
  -- support plus the conditional read identity established separately.
  let R (x : PlaneRay×PlaneField) := absoluteDiskRead p (τ' x.1) x
  let E (x : RawDiskPair) : RadialCode×Fld punctured := (encodeRadial x.1,x.2)
  let Dp (x : RadialCode×Fld punctured) : RawDiskPair := (decodeRadial x.1,x.2)
  have hE : Measurable E := (measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable Dp := (measurable_decodeRadial.comp measurable_fst).prodMk measurable_snd
  letI : StandardBorelSpace (RadialCode×Fld punctured) := StandardBorelSpace.prod
  have hRead := conditional_read_eq_on_code hGJ' hRawGiven hE hD
    (RadTransfer.measurableSet_cont.preimage measurable_fst)
    (fun x hx=>Prod.ext (decodeRadial_encode hx) rfl)
    (hJ.mono fun x hx=>absoluteDiskRead_cont p (τ' x.1) x hx.1)
  obtain ⟨-,hBound⟩ := proper_stop_pull hV (hP.mono fun _ h=>h.1)
    (hJ.mono fun _ h=>⟨h.1,h.2.1⟩) hRayEq hτ
  have hRecP : historyDecode∘CP=ᵐ[P]HP := by
    filter_upwards [hCP,hP] with x hx hp'
    have hc : (x.1.absolute (τ x.1))∈planeCont :=
      ⟨⟨hp'.1.1.1.comp (continuous_const.min continuous_id),hp'.1.1.2.comp (continuous_const.min continuous_id)⟩,
        hp'.1.2.comp (continuous_const.min continuous_id)⟩
    rw [Function.comp_apply,show CP x=historyCode (HP x) from hx,historyDecode_code hc]
  have hPSupport : ∀ᵐ x∂P,x.1.geometricTo (τ x.1) ∧ historyDecode (CP x)=HP x := by
    filter_upwards [hP,hτ.2,hRecP] with x hx ht hr
    exact ⟨N30_1PastGeometry.geometricTo_mono hx.2.1 ht,hr⟩
  have hJSupport : ∀ᵐ x∂J,x.1.generated ∧ Tendsto (pt∘x.1.η) atTop (𝓝 pole) ∧
      τ' x.1≤x.1.exitTime V ∧ x.1.η (x.1.exitTime V)∉points V ∧ historyDecode (CJ x)=HJ x := by
    filter_upwards [hJ,hBound,hRecJ] with x hx hb hr
    obtain ⟨ht,hStop⟩ := exitRay_stopped_of_hit hV.1 hx.1.1.2 (hx.2.1 0).1
      (generated_has_exit hx.2.1 hV.1 (hV.2.2.1.isBounded.subset subset_closure))
    have hh := hStop.1
    change (x.1.exitRay V).η ((x.1.exitRay V).exitTime V)∉points V at hh
    rw [ht] at hh
    exact ⟨hx.2.1,hx.2.2,hb.1,by simpa [PlaneRay.exitRay,PlaneRay.absolute] using hh,hr⟩
  have hPSup := given_ae_fiber_ae hGP' hPSupport
  have hJSup := given_ae_fiber_ae hGJ' hJSupport
  have hPFix := given_record_support_ae hGP'
  have hJFix := given_record_support_ae hGJ'
  have hRawAt : ∀ᵐ c∂J.map CJ,let y := historyDecode c
      y.2.X y.1∈Icc 0 fullTurn ∧ (y.2.lifted p.ρ y.1).legal ∧
      Kraw c=(L (y.2.lifted p.ρ y.1)).map (fun x : DiskPair=>(x.1,restrictField punctured x.2)) := by
    apply ae_read_of_plane_pair (hJ.mono fun _ h=>h.1) hCJm
    filter_upwards [hJ,hRecJ,hKL] with x hx hr hk
    let y := historyDecode (CJ x)
    change y=HJ x at hr
    have hX : (x.1.absolute (τ' x.1)).X (τ' x.1)∈Icc 0 fullTurn := by
      simpa [PlaneRay.absolute] using ((hx.2.1 (τ' x.1)).2.2.2 (τ' x.1) le_rfl).1
    have hword : (x.1.absolute (τ' x.1)).lifted p.ρ (τ' x.1)=x.1.lifted p.ρ (τ' x.1) := by
      simp [PlaneRay.lifted,PlaneRay.absolute,PlaneRay.V]
    intro z
    rw [show z=HJ x from hr]
    refine ⟨hX, hword.symm ▸ N29_2.legal_lifted_of_generated hx.2.1 hp.2 _,?_⟩
    change Kraw (CJ x)=_
    rw [Kernel.comap_apply,show historyDecode (CJ x)=HJ x from hr]
    show K (HJ x)=(L ((x.1.absolute (τ' x.1)).lifted p.ρ (τ' x.1))).map
      (fun x : DiskPair=>(x.1,restrictField punctured x.2))
    rw [hword]
    exact hk
  have hAll : ∀ᵐ c∂P.map CP,let y := historyDecode c
      ∀ (o : Opening) (N : Nest),o.a=y.2.lifted p.ρ y.1→ o.usable N→ o.unforced→
        MapsTo (localCoord (y.2.inv y.1)∘o.f) (closure (points N.outer.inside)) (points V)→
        o.tested N p.q ((KP' c).map (o.fromExit N p y.1)) := by
    filter_upwards [hRet,hPSup,hPFix,hEqObs.1.ae_le hJSup,hEqObs.1.ae_le hJFix,
      hEqObs.1.ae_le hRead,hEqObs.1.ae_le hRawAt] with c hret hpS hpF hjS hjF hread hraw
    let y := historyDecode c
    rcases hraw with ⟨hX,hlegal,hKL'⟩
    have hPFiber : ∀ᵐ x∂KP c,(decodePlane x.1).geometricTo y.1 ∧ (decodePlane x.1).absolute y.1=y.2 := by
      have h := ae_of_ae_map measurable_planeFieldDecode.aemeasurable (show ∀ᵐ x∂(KP c).map planeFieldDecode,
          x.1.geometricTo y.1 ∧ x.1.absolute y.1=y.2 from by
        rw [show (KP c).map planeFieldDecode=KP' c from (Kernel.map_apply _ measurable_planeFieldDecode c).symm]
        filter_upwards [hpS,hpF] with x hx he
        have hr := hx.2
        rw [he] at hr
        change y=(τ x.1,x.1.absolute (τ x.1)) at hr
        have ht := congrArg Prod.fst hr
        change y.1=τ x.1 at ht
        exact ⟨ht.symm ▸ hx.1,by rw [ht];exact (congrArg Prod.snd hr).symm⟩)
      simpa only [KP',Kernel.map_apply _ measurable_planeFieldDecode,planeFieldDecode] using h
    have hJFixed : ∀ᵐ x∂KJ' c,τ' x.1=y.1 ∧ x.1.absolute y.1=y.2 := by
      filter_upwards [hjS,hjF] with x hx he
      have hr := hx.2.2.2.2
      rw [he] at hr
      change y=(τ' x.1,x.1.absolute (τ' x.1)) at hr
      have ht := (congrArg Prod.fst hr).symm
      exact ⟨ht,by rw [←ht];exact (congrArg Prod.snd hr).symm⟩
    have hFixedRead : R=ᵐ[KJ' c]absoluteDiskRead p y.1 :=
      hJFixed.mono fun x hx=>by change absoluteDiskRead p (τ' x.1) x=_;rw [hx.1]
    have hAm : AEMeasurable (absoluteDiskRead p y.1) (KJ' c) := hread.1.congr hFixedRead
    have hReadEq : (KJ' c).map (absoluteDiskRead p y.1)=Kraw c := by
      rw [Measure.map_congr hFixedRead.symm];exact hread.2
    have hAm' : AEMeasurable (absoluteDiskRead p y.1) ((KJ c).map planeFieldDecode) := by
      rw [show (KJ c).map planeFieldDecode=KJ' c from (Kernel.map_apply _ measurable_planeFieldDecode c).symm]
      exact hAm
    have hCodeRead : AEMeasurable (fun x=>absoluteDiskRead p y.1 (planeFieldDecode x)) (KJ c) :=
      hAm'.comp_measurable measurable_planeFieldDecode
    have hReadLaw : (KJ c).map (fun x=>absoluteDiskRead p y.1 (planeFieldDecode x))=Kraw c := by
      change (KJ c).map (absoluteDiskRead p y.1∘planeFieldDecode)=Kraw c
      rw [←AEMeasurable.map_map_of_aemeasurable hAm' measurable_planeFieldDecode.aemeasurable]
      exact (Kernel.map_apply KJ measurable_planeFieldDecode c).symm ▸ hReadEq
    intro y' o N ha hu hun hmap
    change o.a=y.2.lifted p.ρ y.1 at ha
    change MapsTo (localCoord (y.2.inv y.1)∘o.f) (closure (points N.outer.inside)) (points V) at hmap
    change o.tested N p.q ((KP' c).map (o.fromExit N p y.1))
    rw [show KP' c=(KP c).map planeFieldDecode from Kernel.map_apply _ measurable_planeFieldDecode c]
    have hcal := unforced_lifted_calibration hp hX ha hu.1 hun
    have hDS := hSurv _ hlegal
    have hMeas := aemeasurable_survivor_rawWindow hp.1 hu (ha.symm ▸ hDS)
    have hTest := hDisk _ _ _ _ hDS o N ha hu
    have hRawTest : o.tested N p.q ((Kraw c).map (rawWindowRead o N p.q p.b)) := by
      rw [hKL']
      have hsub : punctured≤dWin := by
        change points punctured⊆points dWin
        rw [points_punctured_disk,points_diskWin]
        exact fun _ hz=>hz.1
      have hReadM : Measurable (fun x : DiskPair=>(x.1,restrictField punctured x.2)) :=
        measurable_fst.prodMk ((N2_3R.measurable_restrictField hsub).comp measurable_snd)
      rw [AEMeasurable.map_map_of_aemeasurable (ha ▸ hMeas) hReadM.aemeasurable]
      have he : rawWindowRead o N p.q p.b∘(fun x : DiskPair=>(x.1,restrictField punctured x.2))=
          o.toWindow N p.q p.b p.C := funext fun x=>(toWindow_eq_raw o N hu hcal x).symm
      rw [he]
      exact hTest
    have hQFiber : ∀ᵐ x∂KJ c,let e:=decodePlane x.1
        e.generated ∧ e.absolute y.1=y.2 ∧ y.1≤e.exitTime V ∧ e.η (e.exitTime V)∉points V ∧
        Continuous (e.inward y.1).tip ∧ (∀ t,(e.inward y.1).tip t∈closure D) ∧
        (e.inward y.1).tip 0=o.f 0 ∧ Tendsto (e.inward y.1).tip atTop (𝓝 0) := by
      have h := ae_of_ae_map measurable_planeFieldDecode.aemeasurable (show ∀ᵐ x∂(KJ c).map planeFieldDecode,
        x.1.generated ∧ x.1.absolute y.1=y.2 ∧ y.1≤x.1.exitTime V ∧ x.1.η (x.1.exitTime V)∉points V ∧
        Continuous (x.1.inward y.1).tip ∧ (∀ t,(x.1.inward y.1).tip t∈closure D) ∧
        (x.1.inward y.1).tip 0=o.f 0 ∧ Tendsto (x.1.inward y.1).tip atTop (𝓝 0) from by
        rw [show (KJ c).map planeFieldDecode=KJ' c from (Kernel.map_apply _ measurable_planeFieldDecode c).symm]
        filter_upwards [hjS,hJFixed] with x hx hfix
        obtain ⟨hcont,hD,h0⟩ := inward_tip_geometry hx.1 y.1
        have hW : o.a.w= -x.1.U y.1 := by rw [ha,←hfix.2];simp [PlaneRay.lifted,PlaneRay.absolute,CircleWord.reciprocal]
        have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
        have hz0 : o.z≠0 := fun he=>by simpa [he] using hz
        have hf0 : o.f 0=cis o.a.w := by unfold Opening.f Opening.poleImage;field_simp [hz0,star_ne_zero.2 hz0] <;> ring
        exact ⟨hx.1,hfix.2,hfix.1 ▸ hx.2.2.1,hx.2.2.2.1,hcont,hD,by rw [h0,hf0,hW],
          inward_tip_tendsto_of_pole hx.1 hx.2.1 y.1⟩)
      simpa only [KJ',Kernel.map_apply _ measurable_planeFieldDecode,planeFieldDecode] using h
    exact tested_proper_fiber hAU hVA p y o N hu hmap hret hPFiber hQFiber hCodeRead hReadLaw
      (hKL'.symm ▸ ha ▸ hMeas) hRawTest
  have hFinal : Given P HP id (KP'.comap historyCode measurable_historyCode) :=
    given_relabel KP' hGP' measurable_historyDecode measurable_historyCode hRecP
      (show historyCode∘HP =ᵐ[P] CP from hCP.mono fun _ h=>h.symm)
  refine ⟨KP'.comap historyCode measurable_historyCode,hFinal,?_⟩
  have hHP : AEMeasurable HP P := hFinal.1
  have hCPLaw : P.map CP=(P.map HP).map historyCode := by
    rw [Measure.map_congr hCP,AEMeasurable.map_map_of_aemeasurable measurable_historyCode.aemeasurable hHP]
    rfl
  have hHPcont : ∀ᵐ y∂P.map HP,y.2∈planeCont := by
    apply (ae_map_iff hHP (measurableSet_planeCont.preimage measurable_snd)).2
    exact hP.mono fun x hx=>⟨⟨hx.1.1.1.comp (continuous_const.min continuous_id),
      hx.1.1.2.comp (continuous_const.min continuous_id)⟩,hx.1.2.comp (continuous_const.min continuous_id)⟩
  rw [hCPLaw] at hAll
  filter_upwards [ae_of_ae_map measurable_historyCode.aemeasurable hAll,hHPcont] with y hy hc
  rw [historyDecode_code hc] at hy
  simpa only [Kernel.comap_apply] using hy

end IGBlueprint.Lib.N25_6
