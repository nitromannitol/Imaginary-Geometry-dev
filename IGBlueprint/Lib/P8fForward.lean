import IGBlueprint.Lib.N22_1ForwardAbsoluteExit
import IGBlueprint.Lib.N22_1ResampleRetainsObservation
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N22_1ForwardExitCertificates
import IGBlueprint.Lib.N22_1ForwardExitGiven
import IGBlueprint.Lib.N22_1FixedSeamKernels
import IGBlueprint.Lib.N22_1GivenPullAE
import IGBlueprint.Lib.N22_1AeMapSourceSigma
import IGBlueprint.Lib.N22_1GivenResampleMarginal

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

/-- `forward_absolute_exit_graph_ac` with more of the construction kept: the pair (ray, field on the
collar) has the same null sets as under the plane law, and given the field on the collar the ray and the
field are independent, so that a ray which is read from the field is read from the field on the collar. -/
theorem forward_absolute_exit_joint {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {p : Seed} {U V O : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    {S : Measure (PlaneRay×PlaneField)} (hS : AbsoluteExitLaw p V S)
    (hField : S.map Prod.snd=(P.prod volume).map (model 1 h)) :
    ∃ J : Measure (ExitPair U),ExitPrescription p m V J ∧
      J.map (fun x => (x.1,restrictDist G.A x.2)) ≪ S.map (fun x => (x.1,restrictDist G.A x.2)) ∧
      S.map (fun x => (x.1,restrictDist G.A x.2)) ≪ J.map (fun x => (x.1,restrictDist G.A x.2)) ∧
      ∀ (c : PlaneRay → ℝ) (φ : Fld U → ℝ), Measurable c → Measurable φ →
        (∀ᵐ x ∂J, c x.1 = φ x.2) → ∃ ψ : Fld G.A → ℝ, Measurable ψ ∧
          ∀ᵐ x ∂J, c x.1 = ψ (restrictDist G.A x.2) := by
  haveI : SigmaFinite S := hS.1
  have hUne : (points U).Nonempty := ⟨0,hU.2.2.1⟩
  have hKne : (closure (points V)).Nonempty := ⟨0,subset_closure hV.1⟩
  have hSc : ∀ᵐ x∂S,x.1∈planeCont := hS.2.1.mono fun x hx=>
    continuous_stopped_plane hx.1 hx.2.1
  obtain ⟨Lw,hLw,Lp,hLp,hLwG,hLpG⟩ := exists_fixed_seam_kernels hh.1 G hU.1.2 hU.2.2.2.2
  letI := hLw
  letI := hLp
  let W₀ := (P.prod volume).map (model 1 h)
  let P₀ := gffLaw U m
  letI : IsProbabilityMeasure P₀ := isProbabilityMeasure_gffLaw hU.1.2
    ((continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet)
  let W := W₀.map (restrictDist G.A)
  let Q := P₀.map (restrictDist G.A)
  haveI : SigmaFinite W := sigmaFinite_local_unpinned hh.1.measurable (G.A_nonempty hKne)
  have hWne : (points G.W).Nonempty := (G.A_nonempty hKne).mono G.A_W
  have hEq₁ := proper_equiv_ref hU.1.2 hU.2.2.2.2
    (fun z hz=>G.WU.2 (subset_closure hz)) G.AW.1 G.AW.2 hWne
  have hEq₂ := unpinned_local_equiv G.Wbounded hWne G.AW hh.1
  change Equivalent ((gffLaw U m).map (restrictField G.A)) ((gffLaw G.W (fun _=>0)).map (restrictField G.A)) at hEq₁
  rw [show (restrictField (U:=U) G.A)=restrictDist G.A from funext (restrictField_eq G.A_U),
    show (restrictField (U:=G.W) G.A)=restrictDist G.A from funext (restrictField_eq G.A_W)] at hEq₁
  have hEq : Equivalent Q W := ⟨hEq₁.1.trans hEq₂.2,hEq₂.1.trans hEq₁.2⟩
  let d : Fld G.A→ℝ≥0∞ := ((Q.map (restrictDist G.Y)).rnDeriv (W.map (restrictDist G.Y)))∘restrictDist G.Y
  have hd : Measurable d := (Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist _)
  -- The continuous plane code is the standard Borel source of the
  -- actual resampled proper law.
  let E (x : PlaneRay×PlaneField) : PlaneCode×PlaneField := (encodePlane x.1,x.2)
  let D (x : PlaneCode×PlaneField) : PlaneRay×PlaneField := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let B := S.map E
  have hBD : B.map D=S := by
    have hDE : D∘E=ᵐ[S] id := hSc.mono fun x hx=>by
      change (decodePlane (encodePlane x.1),x.2)=x
      exact Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hD hE,Measure.map_congr hDE,Measure.map_id]
  haveI : SigmaFinite B := by apply SigmaFinite.of_map _ hD.aemeasurable;rw [hBD];infer_instance
  let R (z : PlaneCode×PlaneField) := (D z).1
  let F (z : PlaneCode×PlaneField) := restrictDist G.A (D z).2
  have hR : Measurable R := measurable_fst.comp hD
  have hF : Measurable F := (measurable_restrictDist G.A).comp (measurable_snd.comp hD)
  have hBc : ∀ᵐ z∂B,R z∈planeCont := ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hSc)
  have hObs : B.map F=W := by
    change B.map ((restrictDist G.A∘Prod.snd)∘D)=W
    rw [←Measure.map_map ((measurable_restrictDist G.A).comp measurable_snd) hD,hBD,
      ←Measure.map_map (measurable_restrictDist G.A) measurable_snd,hField]
  -- Obtain the baseline RN identity and exact resampling law from one
  -- genuinely observed marked history of the absolute intensity.
  let τ₀ (e : PlaneRay) := min 0 (e.exitTime V)
  have hRayc : ∀ᵐ e∂S.map Prod.fst,e∈planeCont :=
    (ae_map_iff measurable_fst.aemeasurable measurableSet_planeCont).2 hSc
  have hBRay : B.map R=S.map Prod.fst := by
    change B.map (Prod.fst∘D)=_
    rw [←Measure.map_map measurable_fst hD,hBD]
  have hRayGeom : ∀ᵐ e∂S.map Prod.fst,e∈planeCont ∧ e.stoppedAt V := by
    rw [←hBRay]
    exact ae_map_continuous_ray_sigmaFinite hR.aemeasurable hBc
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ (hSc.and (hS.2.1.mono fun x hx=>hx.1))))
  have hτ₀ := exit_clock_recordStop hRayGeom 0
  have hCert₀ := forward_exit_certificates hh G hV hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hS hτ₀
    (ae_of_all _ fun x=>min_le_right _ _)
  have hSnonzero : S≠0 := by
    intro h0
    have hW0 : W₀=0 := by change (P.prod volume).map (model 1 h)=0; rw [←hField,h0,Measure.map_zero]
    obtain ⟨α,hα⟩ := N30_2BoundaryHilbertSchmidt.exists_unit_anchor (show (points (⊤:Window)).Nonempty from univ_nonempty)
    have hUnit := unpinned_mass_one (P:=P) hh.1.measurable hα
    rw [show (P.prod volume).map (model 1 h)=W₀ from rfl,hW0,Measure.map_zero] at hUnit
    have he := congrArg (fun μ : Measure ℝ=>μ (Icc 0 1)) hUnit
    rw [Real.volume_Icc] at he
    norm_num at he
  haveI : NeZero S := ⟨hSnonzero⟩
  obtain ⟨_,K₀,hK₀,hK₀G,hCertificates⟩ := hCert₀
  obtain ⟨x,hx⟩ := hCertificates.exists
  have hLpFull : Given P₀ (restrictDist G.A) id (G.properGlue Lp) := hx.2.1
  have hRN : Q.rnDeriv W=ᵐ[W] d := hx.2.2.2.1
  have hRN' : d=ᵐ[B.map F] Q.rnDeriv W := hObs.symm ▸ hRN.symm
  have hDensity : d∘F=ᵐ[B] Q.rnDeriv W∘F := ae_of_ae_map hF.aemeasurable hRN'
  haveI : SigmaFinite (B.map F) := hObs.symm ▸ inferInstance
  haveI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (measurable_restrictDist G.A).aemeasurable).2 inferInstance
  let T := B.withDensity (d∘F)
  have hTeq : T=B.withDensity (Q.rnDeriv W∘F) := withDensity_congr_ae hDensity
  obtain ⟨hT,hTmap,hTac⟩ := tilt_to_observation hF (show Q≪B.map F from hObs.symm ▸ hEq.1)
  rw [hObs,←hTeq] at hT hTmap hTac
  letI := hT
  have hTRev : B≪T := by
    rw [hTeq]
    have hPos : ∀ᵐ y∂B.map F,Q.rnDeriv W y≠0 := hObs.symm ▸ (Measure.rnDeriv_pos' hEq.2).mono fun _ hz=>hz.ne'
    exact withDensity_absolutelyContinuous' ((Measure.measurable_rnDeriv Q W).comp hF).aemeasurable
      (ae_of_ae_map hF.aemeasurable hPos)
  let Jraw := T ⊗ₘ (G.properGlue Lp).comap F hF
  let I (z : (PlaneCode×PlaneField)×Fld U) : ExitPair U := (R z.1,z.2)
  let J := Jraw.map I
  have hIm : Measurable I := (hR.comp measurable_fst).prodMk measurable_snd
  haveI : IsProbabilityMeasure Jraw := inferInstance
  haveI : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hIm.aemeasurable).2 inferInstance
  have hJfield : J.map Prod.snd=P₀ := by
    rw [Measure.map_map measurable_snd hIm]
    exact given_resample_marginal hF (measurable_restrictDist G.A) (G.properGlue Lp) hLpFull hTmap
  have hJfst : Jraw.map Prod.fst=T := Measure.fst_compProd _ _
  have hJRay : J.map Prod.fst=T.map R := by
    rw [Measure.map_map measurable_fst hIm]
    change Jraw.map (R∘Prod.fst)=_
    rw [←Measure.map_map hR measurable_fst,hJfst]
  have hSRayAC : S.map Prod.fst≪J.map Prod.fst := by rw [←hBRay,hJRay];exact hTRev.map hR
  have hLift {q : PlaneRay×PlaneField→Prop} (hq : ∀ᵐ x∂S,q x) :
      ∀ᵐ z∂Jraw,q (D z.1) := ae_of_ae_map measurable_fst.aemeasurable
        (hJfst.symm ▸ hTac.ae_le (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hq)))
  have hIc : ∀ᵐ z∂Jraw,(I z).1∈planeCont := hLift hSc
  have hJgeo : ∀ᵐ x∂J,x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
      (p.ρ=0→x.1.passiveTo (x.1.exitTime V)) :=
    ae_map_continuous_pair_sigmaFinite hIm.aemeasurable hIc (hLift hS.2.1)
  have hJRayAC : J.map Prod.fst≪S.map Prod.fst := by rw [←hBRay,hJRay];exact hTac.map hR
  have hRet : ∀ᵐ z∂Jraw,restrictDist G.A z.2=F z.1 :=
    resample_retains_observation hF (measurable_restrictDist G.A) hTmap
      (G.properGlue Lp) hLpFull
  have hQ : Measurable (fun x : ExitPair U => (x.1,restrictDist G.A x.2)) :=
    measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hQJ : J.map (fun x => (x.1,restrictDist G.A x.2))=T.map (fun z => (R z,F z)) := by
    rw [Measure.map_map hQ hIm,←hJfst,Measure.map_map (hR.prodMk hF) measurable_fst]
    exact Measure.map_congr (hRet.mono fun z hz => Prod.ext rfl hz)
  have hQS : S.map (fun x => (x.1,restrictDist G.A x.2))=B.map (fun z => (R z,F z)) := by
    conv_lhs => rw [←hBD]
    have hQ' : Measurable (fun x : PlaneRay×PlaneField => (x.1,restrictDist G.A x.2)) :=
      measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
    rw [Measure.map_map hQ' hD]
    rfl
  refine ⟨J,?_,?_,?_,?_⟩
  · refine ⟨?_,hJgeo,?_⟩
    · have hm : LocallyIntegrableOn m (points U) := (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
      apply (gff_iff hm).2
      refine ⟨inferInstance,measurable_snd,?_⟩
      apply InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq (isZeroBoundaryGFF_gffLaw hU.1.2 hm)
        ((measurable_sub_fld _).comp measurable_snd)
      rw [←Measure.map_map (measurable_sub_fld _) measurable_snd,hJfield]
    · intro τ hτ
      have hRayBound : ∀ᵐ e∂J.map Prod.fst,τ e≤e.exitTime V := by
        rw [Measure.map_map measurable_fst hIm]
        exact ae_map_continuous_ray_sigmaFinite (hR.comp measurable_fst).aemeasurable hIc
          (ae_of_ae_map hIm.aemeasurable hτ.2)
      have hSbound : ∀ᵐ x∂S,τ x.1≤x.1.exitTime V :=
        ae_of_ae_map measurable_fst.aemeasurable (hSRayAC.ae_le hRayBound)
      have hCert := forward_exit_certificates hh G hV hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hS
        (recordStop_mono_ac hSRayAC hτ.1) hSbound
      obtain ⟨hFin,K,hK,hGiven,hCert⟩ := hCert
      letI := hK
      let H₀ := markedObservation τ
      let Hraw := H₀∘D
      have hHraw : AEMeasurable Hraw B :=
        (hBD.symm ▸ hGiven.1).comp_measurable hD
      let H := hHraw.mk Hraw
      have hHm := hHraw.measurable_mk
      have hHlaw : B.map H=S.map H₀ := by
        rw [Measure.map_congr hHraw.ae_eq_mk.symm,
          ←AEMeasurable.map_map_of_aemeasurable (hBD.symm ▸ hGiven.1) hD.aemeasurable,hBD]
      letI : SigmaFinite (B.map H) := hHlaw.symm ▸ hFin
      have hGivenB := given_pull_ae hD K (hBD.symm ▸ hGiven)
      let K' := K.map (restrictDist G.A)
      letI : IsMarkovKernel K' := Kernel.IsMarkovKernel.map _ (measurable_restrictDist G.A)
      have hGivenB' := N20_0.given_kernel_congr
        (N29_2.given_comp_output hGivenB (measurable_restrictDist G.A))
        (ae_of_all _ fun z=>(Kernel.map_apply K (measurable_restrictDist G.A) z).symm)
      have hGivenH : Given B H F K' := RMk.given_congr hGivenB' hHraw.ae_eq_mk (EventuallyEq.rfl)
      have hObsH : H=ᵐ[B] fun x=>(τ (R x),(R x).absolute (τ (R x))) := hHraw.ae_eq_mk.symm
      have hPath : ∀ᵐ x∂B,∃ Q₁ : Measure (Fld U),IsProbabilityMeasure Q₁ ∧
          Given Q₁ (restrictDist G.A) id (G.properGlue Lp) ∧
          (∃ M : Fld U,(R x).grounded p m (τ (R x)) M ∧ ∀ φ : Test U,
            0≤greenCov (points U\(R x).trace (τ (R x))) φ φ ∧
            Q₁.map (fun g=>g φ)=gaussianReal (M φ) (greenCov (points U\(R x).trace (τ (R x))) φ φ).toNNReal) ∧
          ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ (K' (H x)).withDensity d=c • Q₁.map (restrictDist G.A) := by
        filter_upwards [ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hCert),hObsH,
          ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hS.2.1),ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hSbound)] with x hx hr hg hb
        obtain ⟨_,_,_,_,Q₁,hQ₁,hL₁,⟨M,hM,hEval⟩,c,hc,hSeam⟩ := hx
        have hGeo := N30_1PastGeometry.geometricTo_mono hg.2.1.1 hb
        let D' : Window := ⟨points U\(R x).trace (τ (R x)),
          U.isOpen.sdiff (isClosed_trace (R x) _ hGeo.1 hGeo.2.2.1)⟩
        have hDV : D'≤U := sdiff_subset
        have hnon (φ : Test U) : 0≤greenCov (points U\(R x).trace (τ (R x))) φ φ := by
          rw [←show points D'=points U\(R x).trace (τ (R x)) from rfl]
          change 0≤QuantumZipper.zeroGFFTestCov D' φ φ
          rw [N30_2AmbientCov.ambient_cov_eq_inner hU.1.2 hDV]
          exact real_inner_self_nonneg
        refine ⟨Q₁,hQ₁,hL₁,⟨M,hM,fun φ=>⟨hnon φ,hEval φ⟩⟩,ENNReal.ofReal c,
          ENNReal.ofReal_ne_zero_iff.2 hc,ENNReal.ofReal_ne_top,?_⟩
        change H x=H₀ (D x) at hr
        rw [show K'=K.map (restrictDist G.A) from rfl,Kernel.map_apply _ (measurable_restrictDist G.A),hr]
        exact hSeam
      exact forward_exit_given_of_seam hR hBc hF hHm hGivenH (G.properGlue Lp) hd hObsH hPath hT hτ.1.1
  · rw [hQJ,hQS];exact hTac.map (hR.prodMk hF)
  · rw [hQJ,hQS];exact hTRev.map (hR.prodMk hF)
  · intro c φ hc hφ hcφ
    haveI : IsMarkovKernel (G.properGlue Lp) := inferInstance
    refine ⟨fun a => ∫ g,φ g ∂(G.properGlue Lp a),
      (hφ.stronglyMeasurable.integral_kernel (κ:=G.properGlue Lp)).measurable,?_⟩
    have h1 : ∀ᵐ z∂Jraw,c (R z.1)=φ z.2 :=
      ae_of_ae_map hIm.aemeasurable (show ∀ᵐ x∂J,c x.1=φ x.2 from hcφ)
    have h2 := Measure.ae_ae_of_ae_compProd h1
    have h3 : ∀ᵐ z∂T,c (R z)=∫ g,φ g ∂(G.properGlue Lp (F z)) := by
      filter_upwards [h2] with z hz
      have hz' : ∀ᵐ g∂(G.properGlue Lp (F z)),φ g=c (R z) := by
        filter_upwards [hz] with g hg using hg.symm
      rw [integral_congr_ae hz']
      simp
    have h4 : ∀ᵐ z∂Jraw,c (R z.1)=∫ g,φ g ∂(G.properGlue Lp (F z.1)) :=
      ae_of_ae_map measurable_fst.aemeasurable (hJfst.symm ▸ h3)
    have h5 : ∀ᵐ z∂Jraw,c (I z).1=∫ g,φ g ∂(G.properGlue Lp (restrictDist G.A (I z).2)) := by
      filter_upwards [h4,hRet] with z hz hz2
      change c (R z.1)=∫ g,φ g ∂(G.properGlue Lp (restrictDist G.A z.2))
      rw [hz2]
      exact hz
    exact (ae_map_iff hIm.aemeasurable (measurableSet_eq_fun (hc.comp measurable_fst)
      ((hφ.stronglyMeasurable.integral_kernel (κ:=G.properGlue Lp)).measurable.comp
        ((measurable_restrictDist G.A).comp measurable_snd)))).2 h5

end IGBlueprint.Lib.N22_1
