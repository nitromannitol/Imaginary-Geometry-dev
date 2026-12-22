import IGBlueprint.Lib.N25_6TubeEvolution
import IGBlueprint.Lib.N25_6TubeStageCut
import IGBlueprint.Lib.N25_6Tested
import IGBlueprint.Lib.N24_1CompletionCore

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 InteractingSLE
open InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
  InteractingSLE.Restart InteractingSLE.Restart.FlowStopIdentG InteractingSLE.LawUnique
open QuantumZipper

set_option maxHeartbeats 800000 in
/-- The completed chordal law in the arbitrary buffered tube is the
actual reference law. Positive whole-field equivalence transfers the
entire compact joint and its common avoided-translation graph. -/
theorem diskTest_of_diskSurvival {q b C : ℝ} (hq : 0<q) {o : Opening} {N : Nest} (hu : o.usable N)
    {J : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) :
    o.tested N q (J.map (o.toWindow N q b C)) := by
  obtain ⟨Bnd,Q,hQP,F,hEquiv,hF,hLaw,hRead,hEquiv',hDomains,hTrace,hCharProj,
    Ω₀,m₀,P₀,hP₀,𝓦,B,hEv⟩ := exists_tube_evolution hq hu hDS
  letI := hQP
  letI : MeasurableSpace Ω₀ := m₀
  letI := hP₀
  let cfg : TubeClockConfig o := ⟨Bnd,edgeClockM o N,measurable_edgeClockM o N⟩
  let 𝓕 := tubeFiltration cfg hq hu.1 hDS hEquiv'
  let D₀ : DiskPair→ℝ→ℝ := fun x=>tubeDrvM cfg x.1
  let cap : DiskPair→ℝ≥0 := fun x=>tubeStopCap cfg x.1
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  have hWa := adapted_tubeDrvM cfg hq hu.1 hDS hEquiv'
  have hVLa := adapted_tubeVLm cfg hq hu.1 hDS hEquiv'
  have hVRa := adapted_tubeVRm cfg hq hu.1 hDS hEquiv'
  have hStop := tube_capacity_isStoppingTime hq hu hDS hEquiv' Bnd
  have hSafe : ∀ s : ℝ≥0,∀ K : Set ℂ,IsCompact K→K⊆H→
      ∃ A : Set DiskPair,MeasurableSet[𝓕 s] A∧
        ∀ᵐ x∂Q,x∈A↔K⊆H\fwdHull (fun t : ℝ=>D₀ x t.toNNReal) (min s (cap x)) := by
    intro s K hK hKH
    let τ := tubeTauCh cfg s
    have hτ := recordStop_tubeTauCh cfg hq hu.1 hDS (recordStop_edgeClockM hq hu hDS) s
    have ho := opening_full_disk o hz
    have hfK : IsCompact (o.f '' K) := hK.image_of_continuousOn (ho.1.continuousOn.mono hKH)
    have hfKD : o.f '' K⊆D := by
      rintro _ ⟨z,hz,rfl⟩
      exact interior_subset (ho.2.mapsTo (hKH hz))
    obtain ⟨A,hAm,hAe⟩ := exists_readSigma_subset_dom hq hu.1.1.1 hDS hτ hfK hfKD
    have hread_eq : readSigma J (fun x : DiskPair=>x.1.record o.a (τ x.1))=𝓕 s := by
      unfold readSigma 𝓕 tubeFiltration
      congr 1
      ext U
      simp only [mem_setOf_eq,Known]
      exact and_congr_right fun _=>exists_congr fun V=>and_congr_right fun _=>
        ⟨fun h=>hEquiv.1.ae_le h,fun h=>hEquiv.2.ae_le h⟩
    refine ⟨A,hread_eq ▸ hAm,?_⟩
    filter_upwards [hEquiv.1.ae_eq hAe,hDomains s] with x hx hd
    change x∈A↔K⊆_
    have hd' : H∩o.f ⁻¹' (x.1.dom (τ x.1))=
        H\fwdHull (fun t : ℝ=>D₀ x t.toNNReal) (min s (cap x)) := hd
    have hx' : x∈A↔o.f '' K⊆x.1.dom (τ x.1) := Iff.of_eq hx
    rw [←hd',hx',image_subset_iff]
    exact ⟨fun h z hz=>⟨hKH hz,h hz⟩,fun h z hz=>(h hz).2⟩
  let edge := pt ⁻¹' N.inner.edge.trace
  have heCl : IsClosed edge := (N4_1.isCompact_trace _).isClosed.preimage OnePoint.continuous_coe
  have heNe : edge.Nonempty := by
    refine ⟨N.inner.l,?_⟩
    show realPt N.inner.l∈N.inner.edge.trace
    rw [←hu.2.1.1.2.2.2.1]
    exact ⟨0,unitInterval.zero_mem,rfl⟩
  have he0 : (0:ℂ)∉edge := N4_1.cap_root_off_edge hu.2.1
  let R := edgeRule (nL:=o.word.left.length) (nR:=o.word.right.length) edge
  let Ann := edgeAnnRule (nL:=o.word.left.length) (nR:=o.word.right.length) edge
  have hRule : ∀ᵐ x∂Q,
      let γ := killedHistory
        (fun s x=>D₀ x s) (fun i s x=>N6_1.limg (D₀ x) (o.word.xL i) s)
        (fun j s x=>rightImg (D₀ x) (o.word.xR j) s) (fun x=>(cap x:ℝ≥0∞)) x
      0<(cap x:ℝ≥0∞)∧(cap x:ℝ≥0∞)=R γ∧
        (∀ k,Ann k γ<cap x)∧Tendsto (fun k=>Ann k γ) atTop (𝓝 (cap x:ℝ≥0∞)) := by
    filter_upwards [hTrace] with x hx
    obtain ⟨hT,hTime,hS,hgen,hBefore,hHit⟩ := hx
    have hstate : ContinuousOn (fun s : ℝ≥0=>
        (D₀ x s,fun i=>N6_1.limg (D₀ x) (o.word.xL i) s,
          fun j=>rightImg (D₀ x) (o.word.xR j) s)) {s | (s:ℝ≥0∞)<cap x} :=
      ((continuous_tubeDrvM cfg hz x.1).comp NNReal.continuous_coe |>.prodMk
        ((continuous_pi fun i=>(N6_1.isForcePath_limg (continuous_tubeDrvM cfg hz x.1) (o.word.xL i)).1).prodMk
          (continuous_pi fun j=>(InteractingSLE.MartChar.isForcePath_rightImg (continuous_tubeDrvM cfg hz x.1) (o.word.xR j)).1))).continuousOn
    have hγ := InteractingSLE.Restart.StoppedExtendWF.isKilledContHist_killedHistory
      (W:=fun s x=>D₀ x s) (VL:=fun i s x=>N6_1.limg (D₀ x) (o.word.xL i) s)
      (VR:=fun j s x=>rightImg (D₀ x) (o.word.xR j) s) (ζ:=fun x=>(cap x:ℝ≥0∞)) (ω:=x) hstate
    have hread : ∀ p : ℕ×ℕ,(dyadicTime p:ℝ≥0∞)<cap x→
        histTrace 0 (killedHistory (fun s x=>D₀ x s)
          (fun i s x=>N6_1.limg (D₀ x) (o.word.xL i) s)
          (fun j s x=>rightImg (D₀ x) (o.word.xR j) s) (fun x=>(cap x:ℝ≥0∞)) x)
          (dyadicTime p)=tubeTrace cfg x.1 (dyadicTime p) :=
      fun p hp=>histTrace_killedHistory (W:=fun s x=>D₀ x s)
        (VL:=fun i s x=>N6_1.limg (D₀ x) (o.word.xL i) s)
        (VR:=fun j s x=>rightImg (D₀ x) (o.word.xR j) s) (e:=fun x=>(cap x:ℝ≥0∞)) (ω:=x)
        (y:=0) (η:=tubeTrace cfg x.1) hstate (tubeDrvM_zero cfg hz x.1)
        (by simpa only [Complex.ofReal_zero,sub_zero] using hgen) hp
    have hg : ContinuousOn (tubeTrace cfg x.1) (Iic (cap x)) :=
      hgen.2.1.mono fun _ h=>ENNReal.coe_le_coe.2 h
    obtain ⟨hR,hAnn,hlim⟩ := edgeRule_approach heCl heNe he0 hγ hS rfl hg hgen.1 hBefore hHit hread
    exact ⟨ENNReal.coe_pos.2 hS,hR.symm,hAnn,hlim⟩
  obtain ⟨Ω,m,E,base,X,hBase,hBaseLaw,hX,hCoupled,hAgree⟩ :=
    exists_completed_extension_of_characters hq hu.1 F hF hLaw 𝓕 D₀ cap
      (fun x=>continuous_tubeDrvM cfg hz x.1) (fun x=>tubeDrvM_zero cfg hz x.1)
      (fun x _ h=>tubeDrvM_frozen cfg hz x.1 h) hWa hVLa hVRa hStop hCharProj hSafe
      R Ann (measurable_edgeRule edge) (histGalmarino_edgeRule edge)
      (fun k=>measurable_edgeRule (edgeAnnSet edge k)) (fun k=>histGalmarino_edgeRule (edgeAnnSet edge k))
      hRule 𝓦 B hEv
  letI : MeasurableSpace Ω := m
  have hTrace_E := ae_of_ae_map hBase.aemeasurable (hBaseLaw.symm ▸ hTrace)
  have hCut : ∀ᵐ p∂E,(X p).path.through N.inner.edge.trace=o.toEdge N (base p).1 := by
    filter_upwards [hTrace_E,hAgree] with p hp hA
    exact tube_stage_through hu cfg hp.2.1 hp.1 hp.2.2.1 hp.2.2.2.1
      hp.2.2.2.2.1 hp.2.2.2.2.2 hA.1 hA.2.1 hA.2.2.1 hA.2.2.2
  let f : DiskPair→Curve×Fld N.middle.inside := o.toWindow N q b C
  have hCurve : AEMeasurable (o.toEdge N) (J.map Prod.fst) :=
    aemeasurable_toEdge_of_escape o N hu (survivor_tube_paths hq hu hDS)
  have hField : Measurable fun x : DiskPair=>(o.toWindow N q b C x).2 := by
    have he : (fun x : DiskPair=>(o.toWindow N q b C x).2)=
        fun x=>restrictField N.middle.inside (F x) := funext fun x=>(hRead x).symm
    rw [he]
    exact (N25_2.measurable_restrictField (N4_1.inside_le_hWin hu.2.1.2.1)).comp hF
  have hfJ : AEMeasurable f J := (hCurve.comp_measurable measurable_fst).prodMk hField.aemeasurable
  have hfQ := hfJ.mono_ac hEquiv.1
  have hQEq : Q.map f=o.model.experiment N q := by
    have hready := N5_2.ready_of_legal (opening_word_legal hu.1)
    have hModel : o.model.valid N := N4_6.idLaunch_valid hu.2.1 hready
    have hPairLaw : E.map (fun p=>((X p).path,F (base p)))=paired q o.word := by
      have hXF : AEMeasurable (fun p=>(X p,F (base p))) E :=
        (hX.prodMk (hF.comp hBase)).aemeasurable
      have hg : AEMeasurable (fun a : Stage×HField=>(a.1.path,a.2))
          (E.map fun p=>(X p,F (base p))) :=
        hCoupled.symm ▸ N4_1.aemeasurable_pathPair hq (opening_word_legal hu.1).1
      rw [paired,←hCoupled,AEMeasurable.map_map_of_aemeasurable hg hXF]
      rfl
    have hPairMeas : AEMeasurable (fun p=>((X p).path,F (base p))) E := by
      refine ⟨fun p=>(Curve.ofRaw (PathMeasurable.raw (X p)),F (base p)),
        (PathMeasurable.measurable_path'.comp hX).prodMk (hF.comp hBase),?_⟩
      filter_upwards [hAgree] with p hp
      exact Prod.ext (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hp.1)) rfl
    have hReg := ae_of_ae_map hPairMeas (hPairLaw.symm ▸ N4_1.ae_paired_geom hq (opening_word_legal hu.1).1)
    calc
      Q.map f=E.map (f∘base) := by
        rw [←hBaseLaw,AEMeasurable.map_map_of_aemeasurable (hBaseLaw.symm ▸ hfQ) hBase.aemeasurable]
      _=E.map (fun p=>(o.model.segment N (X p).path,o.model.localField N q (F (base p)))) := by
        apply Measure.map_congr
        filter_upwards [hCut,hReg] with p hc hr
        exact Prod.ext (hc.symm.trans (N4_6.segment_id hu.2.1 hready hr.1 hr.2).symm)
          ((hRead (base p)).symm.trans (N4_6.localField_id hu.2.1 q o.word _).symm)
      _=o.model.experiment N q := by
        unfold Launch.experiment
        have hw : o.model.word=o.word := rfl
        rw [hw]
        rw [←hPairLaw,AEMeasurable.map_map_of_aemeasurable
          (hPairLaw.symm ▸ N4_1.aemeasurable_segField hq hu.2.1 hModel) hPairMeas]
        rfl
  have hMapEq : Equivalent (J.map f) (Q.map f) := by
    let fM := hfJ.mk f
    have hEqJ : f=ᵐ[J] fM := hfJ.ae_eq_mk
    have hEqQ := hEquiv.1.ae_eq hEqJ
    rw [Measure.map_congr hEqJ,Measure.map_congr hEqQ]
    exact ⟨hEquiv.2.map hfJ.measurable_mk,hEquiv.1.map hfJ.measurable_mk⟩
  rw [hQEq] at hMapEq
  exact tested_of_equivalent hq hu.2.1 (N5_2.ready_of_legal (opening_word_legal hu.1)) hMapEq

end IGBlueprint.Lib.N25_6
