import IGBlueprint.Lib.N4_1LaunchExperimentPair
import IGBlueprint.Lib.N4_1AmbientReferenceRecordStopRead
import IGBlueprint.Lib.N4_1ConditionalObservation
import IGBlueprint.Lib.N4_1RecordStageAE
import IGBlueprint.Lib.N4_1RecordCovariance
import IGBlueprint.Lib.N4_1CanonicalLaunchRecord
import IGBlueprint.Lib.N4_1RecordForceProfile
import IGBlueprint.Lib.N4_1CanonicalPairGrid
import IGBlueprint.Lib.N4_1AmbientCompletedPhysicalMean
import IGBlueprint.Lib.N4_1AmbientPairedPhysicalMeans
import IGBlueprint.Lib.N4_1AmbientPairedReferenceScalars
import IGBlueprint.Lib.N4_1AmbientCommonReferenceTest
import IGBlueprint.Lib.N4_1AmbientCompletedLaunchBankGrid
import IGBlueprint.Lib.N4_1LaunchInitialRecordChart
import IGBlueprint.Lib.N4_1CommonNormalization
import IGBlueprint.Lib.N4_1CanonicalRecordGrid

set_option autoImplicit false
noncomputable section
open Classical Set Filter Topology MeasureTheory ProbabilityTheory Complex LQGMetric
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage SupercriticalConformalCovariance Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
open N61_1 N2_2Integrand

set_option maxHeartbeats 4000000 in
theorem experiment_equiv_actual_record {N : Nest} {A B : Launch} {q : ℝ} (hq : 0<q)
    (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N q B) :
    Equivalent (A.experiment N q) (B.experiment N q) := by
  haveI : IsProbabilityMeasure (paired q A.word) := isProbabilityMeasure_paired hq hA.1.1
  haveI : IsProbabilityMeasure (paired q B.word) := isProbabilityMeasure_paired hq hB.1.1
  haveI : IsFiniteMeasure (A.experiment N q) := by unfold Launch.experiment; infer_instance
  haveI : IsFiniteMeasure (B.experiment N q) := by unfold Launch.experiment; infer_instance
  have hAC := experiment_path_equiv hq hN hA hB hAB
  obtain ⟨L,R,x,hL,hRi,hRx,hxm,hm⟩ := exists_common_buffer hN hA hAB
  have hx : x∈Ioo N.inner.r N.middle.r := ⟨hRi.trans hRx,hxm⟩
  have hmL := hm L (by simp)
  have hmR := hm R (by simp)
  let KA := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
  let KB := H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)
  have hKA : IsHPHull KA := launch_target_outer_hull hN hA hx
  have hKB : IsHPHull KB := launch_target_outer_hull hN hB hx
  let φ := mapOut KA
  let ψ := mapOut KB
  have hφ : IsMapOut KA φ := ConformalImage.isMapOut_mapOut hKA
  have hψ : IsMapOut KB ψ := ConformalImage.isMapOut_mapOut hKB
  obtain ⟨c,nAL,nAR,nBL,nBR,hAL,hAR,hBL,hBR,hc,hu,hv,hcum,hlaw,hmAL,hmAR,hmBL,hmBR,hoAL,hoAR,hoBL,hoBR,hchart⟩ :=
    common_target_words_data hq hN hA hB hAB hx hL.1 hL.2 hRi hRx hmL hmR hKA hKB hφ hψ
  have hL0 : L<0 := hL.2.trans hN.1.1
  have hR0 : 0<R := hN.1.2.1.trans hRi
  have hI : Icc L R⊆Ioo N.outer.l N.outer.r := fun y hy =>
    ⟨(hN.2.2.2.2.1.trans hL.1).trans_le hy.1,hy.2.trans_lt (hRx.trans (hxm.trans hN.2.2.2.2.2.1))⟩
  have hleft (E : Launch) (hE : E.valid N) : E.wall L<0 := by
    rw [← wall_origin hE]
    exact hE.2.2.2.2.2.2.2.2.1 (Ioo_subset_Icc_self (hI ⟨le_rfl,(hL0.trans hR0).le⟩))
      (Ioo_subset_Icc_self (hI ⟨hL0.le,hR0.le⟩)) hL0
  have hright (E : Launch) (hE : E.valid N) : 0<E.wall R := by
    rw [← wall_origin hE]
    exact hE.2.2.2.2.2.2.2.2.1 (Ioo_subset_Icc_self (hI ⟨hL0.le,hR0.le⟩))
      (Ioo_subset_Icc_self (hI ⟨(hL0.trans hR0).le,le_rfl⟩)) hR0
  let u := prefixWord A.word hAL hAR (initialRealChart (A.wall x) φ)
  let v := prefixWord B.word hBL hBR (fun y => initialRealChart (B.wall x) ψ y/c)
  let v' := prefixWord B.word hBL hBR (initialRealChart (B.wall x) ψ)
  have hv' : wdil c v=v' := prefixWord_dilate hBL hBR _ hc
  have hv'r : v'.ready := hv' ▸ prefixWord_normalization_ready hv hc
  have hvnorm : wdil c⁻¹ v'=v := prefixWord_normalize hBL hBR _ hc
  have hunorm : wdil 1 u=u := by simp [wdil]
  let cB : ℝ≥0 := ⟨c^2,sq_nonneg c⟩
  have hcB : cB≠0 := by
    intro he
    have h : (cB:ℝ)=0 := by rw [he,NNReal.coe_zero]
    exact (pow_ne_zero 2 hc.ne') h
  have hsqrtB : √(cB:ℝ)=c := Real.sqrt_sq hc.le
  let F₀ := targetPhysicalChart A x φ
  let G₀ := targetPhysicalChart B x ψ
  obtain ⟨hFc,hFi,_,_⟩ := target_physical_chart hN hA hx hL.1.le hL.2 hRi hRx hKA hφ
  have hFGA : EqOn F₀ (dilation (√((1:ℝ≥0):ℝ))⁻¹ ∘ targetPhysicalChart A x φ)
      (closure (onSphere N.inner.inside)) := by
    intro p hp
    simp only [NNReal.coe_one,Real.sqrt_one,inv_one,Function.comp_apply]
    change F₀ p=dilation 1 (F₀ p)
    have h1 (z : Sph) : dilation 1 z=z := by
      induction z using OnePoint.rec with
      | infty => rfl
      | coe z =>
        change pt ((1:ℂ)*z)=pt z
        rw [one_mul]
    exact (h1 _).symm
  have hFGB : EqOn F₀ (dilation (√(cB:ℝ))⁻¹ ∘ G₀) (closure (onSphere N.inner.inside)) := by
    rw [hsqrtB]
    exact common_reference_chart_normalized hN hc hchart
  have hRef : (chordal q v').map (referenceRecord N G₀)=(chordal q u).map (referenceRecord N F₀) := by
    have h := reference_law_dilate hN hA hB hx hL.1.le hL.2 hRi hRx hKA hKB hφ hψ hc hchart hq hv
    rw [hv',←hlaw] at h
    exact h
  obtain ⟨R₀,hR₀m,hR₀c,hR₀read⟩ := exists_ambient_reference_physical_read (N:=N) hFc hFi
  obtain ⟨eA,XA,fA,hCCA,hLawA⟩ := exists_paired_launch_coupling hq hA.1.1
  obtain ⟨eB,XB,fB,hCCB,hLawB⟩ := exists_paired_launch_coupling hq hB.1.1
  obtain ⟨FA,BA,hCA⟩ := hCCA.2.1
  obtain ⟨FB,BB,hCB⟩ := hCCB.2.1
  haveI := hCA.1
  haveI := hCB.1
  let rA := N2_2.recordedDrive_of_coupling hCA
  let rB := N2_2.recordedDrive_of_coupling hCB
  obtain ⟨σA,hσA,ZA,hZAm,hgeomA,hjointA,pA,MA,CA,hpA,hpairA,hlocalA,hMAm,hCAm,hmeanA,hcovA,hcharA⟩ :=
    launch_conditional_closed_of_coupling hq hN hA hCCA hLawA hCA rA
  obtain ⟨σB,hσB,ZB,hZBm,hgeomB,hjointB,pB,MB,CB,hpB,hpairB,hlocalB,hMBm,hCBm,hmeanB,hcovB,hcharB⟩ :=
    launch_conditional_closed_of_coupling hq hN hB hCCB hLawB hCB rB
  have hZA : eA.law.map ZA=(A.experiment N q).fst :=
    (Measure.map_congr (hgeomA.mono fun _ h=>h.2.2.2.2.1)).trans (experiment_fst_of_coupling hq hN hA hLawA).symm
  have hZB : eB.law.map ZB=(B.experiment N q).fst :=
    (Measure.map_congr (hgeomB.mono fun _ h=>h.2.2.2.2.1)).trans (experiment_fst_of_coupling hq hN hB hLawB).symm
  haveI : IsProbabilityMeasure (A.experiment N q).fst := by
    rw [←hZA]
    exact (Measure.isProbabilityMeasure_map_iff hZAm.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (B.experiment N q).fst := by
    rw [←hZB]
    exact (Measure.isProbabilityMeasure_map_iff hZBm.aemeasurable).2 inferInstance
  have hGoodA := hgeomA.and hCCA.2.2
  have hGoodA' : ∀ᵐ ω ∂eA.law, (XA ω).generated ∧ (XA ω).toDrive.frozen A.word ∧
      0<σA ω ∧ σA ω≠⊤ ∧ σA ω≤(XA ω).life ∧ ZA ω=A.segment N (XA ω).path ∧
      (∀ t<(σA ω).toNNReal,pt ((XA ω).η t)∉A.embed '' N.inner.edge.trace) ∧
      (σA ω=(XA ω).life ∨ pt ((XA ω).η (σA ω).toNNReal)∈A.embed '' N.inner.edge.trace) :=
    hGoodA.mono fun _ h => ⟨h.1.1,h.2.1,h.1.2⟩
  have hGoodB' : ∀ᵐ ω ∂eB.law, (XB ω).generated ∧ (XB ω).toDrive.frozen B.word ∧
      0<σB ω ∧ σB ω≠⊤ ∧ σB ω≤(XB ω).life ∧ ZB ω=B.segment N (XB ω).path ∧
      (∀ t<(σB ω).toNNReal,pt ((XB ω).η t)∉B.embed '' N.inner.edge.trace) ∧
      (σB ω=(XB ω).life ∨ pt ((XB ω).η (σB ω).toNNReal)∈B.embed '' N.inner.edge.trace) :=
    (hgeomB.and hCCB.2.2).mono fun _ h => ⟨h.1.1,h.2.1,h.1.2⟩
  obtain ⟨GA,RA,hGA,hRAm,hRAc,hRAg,hRAread⟩ := exists_protected_record_reader hN hA
  obtain ⟨GB,RB,hGB,hRBm,hRBc,hRBg,hRBread⟩ := exists_protected_record_reader hN hB
  let RoA := fun d => ((RA d).life,(RA d).W)
  let RoB := fun d => ((RB d).life,(RB d).W)
  have hRoAm : Measurable RoA := (PathMeasurable.measurable_life.comp hRAm).prodMk
    (measurable_pi_iff.2 fun t => (N4_1Stage.measurable_W_at t).comp hRAm)
  have hRoBm : Measurable RoB := (PathMeasurable.measurable_life.comp hRBm).prodMk
    (measurable_pi_iff.2 fun t => (N4_1Stage.measurable_W_at t).comp hRBm)
  have hRoAc : ∀ d, Continuous (RoA d).2 := fun d => (hRAc d).1
  have hRoBc : ∀ d, Continuous (RoB d).2 := fun d => (hRBc d).1
  have hRoAread := protected_record_driver_read hN hA (R:=RA) (fun a d hg hW h0 hp hf hfr hpath htr =>
    (hRAread a d hg hW h0 hp hf hfr hpath htr).2)
  have hRoBread := protected_record_driver_read hN hB (R:=RB) (fun a d hg hW h0 hp hf hfr hpath htr =>
    (hRBread a d hg hW h0 hp hf hfr hpath htr).2)
  have hStageA := (launch_record_stage_ae hN hA hZAm hGA hRAm hRAc hRAg hRAread hGoodA' hCA.2.1.1.2.2.2.2).1
  have hStageB := (launch_record_stage_ae hN hB hZBm hGB hRBm hRBc hRBg hRBread hGoodB' hCB.2.1.1.2.2.2.2).1
  rw [hZA] at hStageA
  rw [hZB] at hStageB
  have hStageB' := hAC.1.ae_le hStageB
  obtain ⟨d₀,h₀A,h₀B⟩ := (hStageA.and hStageB').exists
  let a₀ := recordForceStage A.word (RA d₀)
  let b₀ := recordForceStage B.word (RB d₀)
  obtain ⟨hJoA,hdA,hiA,hψHA,hndA,hEqA,hJA,α,hα,hαlim⟩ :=
    launch_initial_record_chart hN hA hx hL.1.le hL.2 hRi hRx (hleft A hA) (hright A hA)
      h₀A.1 (hRAc d₀).1 h₀A.2.1 h₀A.2.2.1 h₀A.2.2.2.1.ge (fun t _=>h₀A.2.2.2.2.2.1 t)
  obtain ⟨hJoB,hdB,hiB,hψHB,hndB,hEqB,hJB,β,hβ,hβlim⟩ :=
    launch_initial_record_chart hN hB hx hL.1.le hL.2 hRi hRx (hleft B hB) (hright B hB)
      h₀B.1 (hRBc d₀).1 h₀B.2.1 h₀B.2.2.1 h₀B.2.2.2.1.ge (fun t _=>h₀B.2.2.2.2.2.1 t)
  let JA := H∩(Sec7.targetChange (A.wall x)) ⁻¹' KAᶜ
  let JB := H∩(Sec7.targetChange (B.wall x)) ⁻¹' KBᶜ
  let ψA := fun z => φ (Sec7.targetChange (A.wall x) z)-(recordImageValue (A.wall x) KA (fun _ => 0) 0:ℂ)
  let ψB := fun z => ψ (Sec7.targetChange (B.wall x) z)-(recordImageValue (B.wall x) KB (fun _ => 0) 0:ℂ)
  have hchart' := common_initial_outer_scale hN hA hB hx hL.1.le hL.2 hRi hRx hKA hKB hφ hψ hc hchart
  have hchartN : EqOn (fun z => ψB (localCoord B.embed z)/(c:ℂ)) (ψA ∘ localCoord A.embed)
      (points N.outer.inside) := by
    intro z hz
    change ψB (localCoord B.embed z)/(c:ℂ)=ψA (localCoord A.embed z)
    have hA' : ψA (localCoord A.embed z)=targetInitialChart (A.wall x) φ (localCoord A.embed z) := hEqA (hJA hz)
    have hB' : ψB (localCoord B.embed z)=targetInitialChart (B.wall x) ψ (localCoord B.embed z) := hEqB (hJB hz)
    rw [hA',hB',hchart' z hz]
    exact mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hc.ne')
  have hlift := common_reference_lift hN hA hB hAB hx hL hφ hψ hα hβ hαlim hβlim
  let ΨA := JA.piecewise ψA (fun _=>0)
  let ΨB := JB.piecewise (fun z=>ψB z/(c:ℂ)) (fun _=>0)
  let αA := JA.piecewise α (fun _=>0)
  let αB := JB.piecewise β (fun _=>0)
  have hcharts : EqOn (ΨA ∘ localCoord A.embed) (ΨB ∘ localCoord B.embed) (points N.outer.inside) := by
    intro z hz
    change ΨA (localCoord A.embed z)=ΨB (localCoord B.embed z)
    rw [show ΨA (localCoord A.embed z)=ψA (localCoord A.embed z) from piecewise_eq_of_mem _ _ _ (hJA hz),
      show ΨB (localCoord B.embed z)=ψB (localCoord B.embed z)/(c:ℂ) from piecewise_eq_of_mem _ _ _ (hJB hz)]
    exact (hchartN hz).symm
  have hlifts : EqOn (fun z=>αA (localCoord A.embed z)+A.arg z)
      (fun z=>αB (localCoord B.embed z)+B.arg z) (points N.outer.inside) := by
    intro z hz
    change αA (localCoord A.embed z)+A.arg z=αB (localCoord B.embed z)+B.arg z
    rw [show αA (localCoord A.embed z)=α (localCoord A.embed z) from piecewise_eq_of_mem _ _ _ (hJA hz),
      show αB (localCoord B.embed z)=β (localCoord B.embed z) from piecewise_eq_of_mem _ _ _ (hJB hz)]
    exact hlift hz
  have hJAphys : localCoord A.embed '' points N.middle.inside⊆JA := by
    rintro _ ⟨z,hz,rfl⟩
    exact hJA (middle_subset_outer hN hz)
  have hJBphys : localCoord B.embed '' points N.middle.inside⊆JB := by
    rintro _ ⟨z,hz,rfl⟩
    exact hJB (middle_subset_outer hN hz)
  let dA := fun d z => ambientRecordPointTarget q A.word u RoA R₀ JA ΨA αA (d,localCoord A.embed z)
  let dB := fun d z => ambientRecordPointTarget q B.word v RoB R₀ JB ΨB αB (d,localCoord B.embed z)
  have htest (ξ : Test N.middle.inside) :
      ∃ (m : ℝ) (j : Curve → ℝ),
      (∀ᵐ d ∂(A.experiment N q).fst, Integrable (fun z=>dA d z*ξ z) ∧
        Integrable (fun z=>chi q*(α (localCoord A.embed z)+A.arg z)*ξ z) ∧
        MA d ξ=m-j d-against (fun z=>chi q*(α (localCoord A.embed z)+A.arg z)) ξ-against (dA d) ξ) ∧
      (∀ᵐ d ∂(B.experiment N q).fst, Integrable (fun z=>dB d z*ξ z) ∧
        Integrable (fun z=>chi q*(β (localCoord B.embed z)+B.arg z)*ξ z) ∧
        MB d ξ=m-j d-against (fun z=>chi q*(β (localCoord B.embed z)+B.arg z)) ξ-against (dB d) ξ) := by
    obtain ⟨ξA,_,hξA⟩ := ambient_test_push hJoA hdA hiA hψHA hndA (pA ξ) ((hpA ξ).trans hJAphys)
    obtain ⟨ξB,_,hξB⟩ := ambient_test_push hJoB hdB hiB hψHB hndB (pB ξ) ((hpB ξ).trans hJBphys)
    have hpairRef := ambient_common_reference_test ξ (pA ξ) (pB ξ) ξA ξB (fun f=>hpairA f ξ)
      (fun f=>hpairB f ξ) hξA hξB hc (hchartN.mono (middle_subset_outer hN))
    obtain ⟨j,hjm,hjlim⟩ := exists_ambient_full_reference_law hN hA hx hL.1.le hL.2 hRi hRx hKA hφ hq hu
      hR₀m hR₀c hR₀read ξA
    have hRefScalars := ambient_paired_reference_scalars (c:=cB) hcB hu.1
      (show (wdil (√(cB:ℝ))⁻¹ v').ordered by rw [hsqrtB,hvnorm]; exact hv.1)
      (fun s r=>by rw [hsqrtB,hvnorm]; exact hcum s r) ξA ξB (by rw [hsqrtB]; exact hpairRef)
      hRef.symm hjlim
    have hAmean := ambient_completed_physical_mean hN hA hx hL.1.le hL.2 hRi hRx (hleft A hA) (hright A hA)
      hKA hq hAL hAR (fun i=>⟨(hmAL i).1.le,hA.1.1.2.1 _⟩) (fun i=>⟨hA.1.1.2.2.2 _,(hmAR i).2.le⟩)
      (fun i hi=>(hoAL i hi).le) (fun i hi=>(hoAR i hi).le) hu hCA hCCA.1 rA hσA hGoodA'
      ξ (pA ξ) ξA ξA (fun f=>hpairA f ξ) hMAm hZAm (hmeanA ξ) hFc hFi
      (c:=1) one_ne_zero hR₀m hR₀c hR₀read hRoAm hRoAc hRoAread hjm
      (fun f=>by simp) hJoA.measurableSet hdA.continuousOn hψHA hα.1 hα.2 hαlim
      ((hpA ξ).trans hJAphys) hξA hJAphys hFGA (by
        simp only [NNReal.coe_one,Real.sqrt_one,inv_one]
        change TendstoInMeasure ((chordal q u).map (referenceRecord N F₀))
          (ambientReferenceSum q (wdil 1 u) R₀ ξA) atTop j
        rw [hunorm]
        exact hjlim)
    have hBmean := ambient_completed_physical_mean hN hB hx hL.1.le hL.2 hRi hRx (hleft B hB) (hright B hB)
      hKB hq hBL hBR (fun i=>⟨(hmBL i).1.le,hB.1.1.2.1 _⟩) (fun i=>⟨hB.1.1.2.2.2 _,(hmBR i).2.le⟩)
      (fun i hi=>(hoBL i hi).le) (fun i hi=>(hoBR i hi).le) hv'r hCB hCCB.1 rB hσB hGoodB'
      ξ (pB ξ) ξB ξA (fun f=>hpairB f ξ) hMBm hZBm (hmeanB ξ) hFc hFi
      hcB hR₀m hR₀c hR₀read hRoBm hRoBc hRoBread hjm (by rw [hsqrtB]; exact hpairRef)
      hJoB.measurableSet hdB.continuousOn hψHB hβ.1 hβ.2 hβlim
      ((hpB ξ).trans hJBphys) hξB hJBphys hFGB hRefScalars.2
    rw [hZA] at hAmean
    rw [hZB] at hBmean
    refine ⟨against (u.mean q) ξA,j,?_,?_⟩
    · simpa only [NNReal.coe_one,Real.sqrt_one,inv_one,ofReal_one,div_one,hunorm,dA,ΨA,αA,ψA,JA,KA,φ,u,RoA] using hAmean
    · rw [←hRefScalars.1] at hBmean
      simpa only [hsqrtB,hvnorm,dB,ΨB,αB,ψB,JB,KB,ψ,v,v',RoB] using hBmean
  have hTestMean := ambient_paired_physical_means hAC.1 (M₁:=MA) (M₂:=MB) (d₁:=dA) (d₂:=dB)
    (fun z hz => congrArg (fun t=>chi q*t) (hlift (middle_subset_outer hN hz))) htest
  obtain ⟨D,hD⟩ := TopologicalSpace.exists_dense_seq ℂ
  have hgridA := ambient_completed_launch_bank_grid hN hA hx hL.1.le hL.2 hRi hRx (hleft A hA) (hright A hA)
    hKA hq hAL hAR (fun i=>⟨(hmAL i).1.le,hA.1.1.2.1 _⟩) (fun i=>⟨hA.1.1.2.2.2 _,(hmAR i).2.le⟩)
    hoAL hoAR hu hCA hCCA.1 rA hσA hGoodA' hFc hFi (c:=1) one_ne_zero hR₀m hR₀c hR₀read
    hRoAm hRoAc hRoAread hZAm D (v₀:=u) hu.1 hJoA.measurableSet
    (by simpa only [NNReal.coe_one,Real.sqrt_one,ofReal_one,div_one] using hdA.continuousOn)
    hα.1 hα.2 hαlim hJA hFGA
    (by simp only [NNReal.coe_one,Real.sqrt_one,inv_one]; change (wdil 1 u).ordered; rw [hunorm]; exact hu.1)
    (fun s r=>by simp only [NNReal.coe_one,Real.sqrt_one,inv_one]; change u.cum s r=(wdil 1 u).cum s r; rw [hunorm])
  have hgridB := ambient_completed_launch_bank_grid hN hB hx hL.1.le hL.2 hRi hRx (hleft B hB) (hright B hB)
    hKB hq hBL hBR (fun i=>⟨(hmBL i).1.le,hB.1.1.2.1 _⟩) (fun i=>⟨hB.1.1.2.2.2 _,(hmBR i).2.le⟩)
    hoBL hoBR hv'r hCB hCCB.1 rB hσB hGoodB' hFc hFi hcB hR₀m hR₀c hR₀read
    hRoBm hRoBc hRoBread hZBm D (v₀:=u) hu.1 hJoB.measurableSet
    (by rw [hsqrtB]; exact hdB.continuousOn.div_const _) hβ.1 hβ.2 hβlim hJB hFGB
    (by rw [hsqrtB,hvnorm]; exact hv.1) (fun s r=>by rw [hsqrtB,hvnorm]; exact hcum s r)
  rw [hZA] at hgridA
  rw [hZB] at hgridB
  have hGridA : ∀ᵐ d ∂(A.experiment N q).fst, ambientPhysicalBankGrid D (points N.outer.inside)
      (ambientRecordPassive RoA d (A.wall L)-(RoA d).2 (RoA d).1.toNNReal)
      (ambientRecordPassive RoA d (A.wall R)-(RoA d).2 (RoA d).1.toNNReal)
      (ambientRecordLiveForward RoA d ∘ localCoord A.embed) (dA d) := by
    simpa only [NNReal.coe_one,Real.sqrt_one,ofReal_one,div_one,dA,ΨA,αA,JA,KA,ψA,φ,RoA] using hgridA
  have hGridB : ∀ᵐ d ∂(B.experiment N q).fst, ambientPhysicalBankGrid D (points N.outer.inside)
      (ambientRecordPassive RoB d (B.wall L)-(RoB d).2 (RoB d).1.toNNReal)
      (ambientRecordPassive RoB d (B.wall R)-(RoB d).2 (RoB d).1.toNNReal)
      (ambientRecordLiveForward RoB d ∘ localCoord B.embed)
      (fun z=>ambientRecordPointTarget q B.word u RoB R₀ JB ΨB αB (d,localCoord B.embed z)) := by
    simpa only [hsqrtB,ΨB,αB,JB,KB,ψB,ψ,RoB] using hgridB
  have hcovA' (i j : CoordJ) := launch_record_covariance_ae hN hA hZAm
    (hGoodA'.mono fun _ h=>⟨h.1,h.2.1.1,h.2.2⟩) (pA (comb N.middle.inside i)) (pA (comb N.middle.inside j))
    (hCAm i j) (hcovA i j)
  have hcovB' (i j : CoordJ) := launch_record_covariance_ae hN hB hZBm
    (hGoodB'.mono fun _ h=>⟨h.1,h.2.1.1,h.2.2⟩) (pB (comb N.middle.inside i)) (pB (comb N.middle.inside j))
    (hCBm i j) (hcovB i j)
  have hCovA := ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>hcovA' i j
  have hCovB := ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>hcovB' i j
  rw [hZA] at hCovA
  rw [hZB] at hCovB
  have htrace : ∀ᵐ d ∂(A.experiment N q).fst, d.trace⊆closure (onSphere N.inner.inside) := by
    rw [←hZA]
    apply (ae_map_iff hZAm.aemeasurable (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2
    filter_upwards [hgeomA] with ω h
    rw [h.2.2.2.2.1]
    exact physical_segment_trace_inner hN hA (by simpa [realPt] using N4_3Start.path_start h.1) (trace_path_subset h.1)
  apply experiment_equiv_of_field_fibers hq hN hA hB hAB
  filter_upwards [htrace,hStageA,hStageB',hCovA,hAC.1.ae_le hCovB,hcharA,hAC.1.ae_le hcharB,
    hTestMean,hGridA,hAC.1.ae_le hGridB] with d hd hsta hstb hca hcb hcha hchb htest hga hgb
  let a := recordForceStage A.word (RA d)
  let b := recordForceStage B.word (RB d)
  let s := a.life.toNNReal
  let t := b.life.toNNReal
  obtain ⟨haga,ha0,hs,hal,hap,hcapA,haL,haR⟩ := hsta
  obtain ⟨hbga,hb0,ht,hbl,hbp,hcapB,hbL,hbR⟩ := hstb
  have haw : Continuous a.W := (hRAc d).1
  have hbw : Continuous b.W := (hRBc d).1
  obtain ⟨p⟩ := generated_record_protection hN hA hx hL.1.le hL.2 hRi hRx haga haw ha0 hs hal.ge (fun r _=>hcapA r) hφ
  obtain ⟨r⟩ := generated_record_protection hN hB hx hL.1.le hL.2 hRi hRx hbga hbw hb0 ht hbl.ge (fun r _=>hcapB r) hψ
  have hCov₁ (i j : CoordJ) : CA d i j=greenCov (H\(a.η '' Icc 0 s))
      (pA (comb N.middle.inside i)) (pA (comb N.middle.inside j)) := by
    rw [hca i j,←hap]
    exact record_stage_cov_read haga hs hal _ _
  have hCov₂ (i j : CoordJ) : CB d i j=greenCov (H\(b.η '' Icc 0 t))
      (pB (comb N.middle.inside i)) (pB (comb N.middle.inside j)) := by
    rw [hcb i j,←hbp]
    exact record_stage_cov_read hbga ht hbl _ _
  let Mref := ambientReferenceActiveMean q u R₀ d
  have hRefMean : ambientReferenceActiveMean q v R₀ d=Mref := by
    funext z
    exact (ambient_cumulative_reference_active_mean hu.1 hv.1 hcum q R₀ d z).symm
  have hDisA := canonical_record_discrepancy_direct (q:=q) hA haw (v:=u) (R₂:=R₀) d (show RoA d=((RA d).life,(RA d).W) from rfl)
    (ψ:=ΨA) (α:=αA) hJA
  have hDisB := canonical_record_discrepancy_direct (q:=q) hB hbw (v:=v) (R₂:=R₀) d (show RoB d=((RB d).life,(RB d).W) from rfl)
    (ψ:=ΨB) (α:=αB) hJB
  let δ := fun z=>canonicalLaunchDiscrepancy q A a s Mref ΨA αA z-
    canonicalLaunchDiscrepancy q B b t Mref ΨB αB z
  have hEqδ : ∀ z∈points N.outer.inside, δ z=dB d z-dA d z := by
    intro z hz
    have ha := hDisA z hz
    have hb := hDisB z hz
    rw [hRefMean] at hb
    change canonicalLaunchDiscrepancy q A a s Mref ΨA αA z= -dA d z at ha
    change canonicalLaunchDiscrepancy q B b t Mref ΨB αB z= -dB d z at hb
    unfold δ
    rw [ha,hb]
    ring
  have htesteq (ξ : Test N.middle.inside) : (fun z=>δ z*ξ z)=(fun z=>(dB d z-dA d z)*ξ z) := by
    funext z
    by_cases hz : z∈points N.middle.inside
    · rw [hEqδ z (middle_subset_outer hN hz)]
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (ξ.tsupport_subset h)),mul_zero,mul_zero]
  have hInt (ξ : Test N.middle.inside) : Integrable (fun z=>δ z*ξ z) := by rw [htesteq]; exact htest.1 ξ
  have hMean (ξ : Test N.middle.inside) : MA d ξ-MB d ξ=∫ z,δ z*ξ z := by
    rw [htesteq]
    exact htest.2 ξ
  have haLc (i : Fin A.word.left.length) : Continuous (a.toDrive.left A.word i) := by rw [recordForceStage_left]; exact recordLeft_continuous haw _
  have haRc (i : Fin A.word.right.length) : Continuous (a.toDrive.right A.word i) := by rw [recordForceStage_right]; exact recordRight_continuous haw _
  have hbLc (i : Fin B.word.left.length) : Continuous (b.toDrive.left B.word i) := by rw [recordForceStage_left]; exact recordLeft_continuous hbw _
  have hbRc (i : Fin B.word.right.length) : Continuous (b.toDrive.right B.word i) := by rw [recordForceStage_right]; exact recordRight_continuous hbw _
  have haL0 (i : Fin A.word.left.length) : a.toDrive.left A.word i 0=A.word.xL i := by
    rw [recordForceStage_left]; exact recordLeft_zero haw ha0 (hA.1.1.2.1 i)
  have haR0 (i : Fin A.word.right.length) : a.toDrive.right A.word i 0=A.word.xR i := by
    rw [recordForceStage_right]; exact recordRight_zero haw ha0 (hA.1.1.2.2.2 i)
  have hbL0 (i : Fin B.word.left.length) : b.toDrive.left B.word i 0=B.word.xL i := by
    rw [recordForceStage_left]; exact recordLeft_zero hbw hb0 (hB.1.1.2.1 i)
  have hbR0 (i : Fin B.word.right.length) : b.toDrive.right B.word i 0=B.word.xR i := by
    rw [recordForceStage_right]; exact recordRight_zero hbw hb0 (hB.1.1.2.2.2 i)
  have hbankA := canonical_record_grid_bound hA haw ha0 (v:=u) (R₂:=R₀)
    (d:=d) (show RoA d=((RA d).life,(RA d).W) from rfl) hJA p.leftFlow p.rightFlow hga
  have hbankB := canonical_record_grid_bound hB hbw hb0 (v:=u) (R₂:=R₀)
    (d:=d) (show RoB d=((RB d).life,(RB d).W) from rfl) hJB r.leftFlow r.rightFlow hgb
  exact actual_pair_field_of_canonical_grid hN hA hB hAB hd haga hbga haw hbw ha0 hb0 hs ht hal hbl hap hbp
    haLc haRc hbLc hbRc haL haR hbL hbR haL0 haR0 hbL0 hbR0 hx hL.1.le hL.2 hRi hRx
    (hleft A hA) (hright A hA) (hleft B hB) (hright B hB) hD hcharts hlifts pA pB hpairA hpairB
    (MA d) (MB d) (CA d) (CB d) hCov₁ hCov₂ hcha hchb hInt hMean hbankA hbankB

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.experiment_equiv_actual_record

