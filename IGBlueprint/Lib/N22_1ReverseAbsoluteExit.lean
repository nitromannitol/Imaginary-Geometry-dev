import IGBlueprint.Lib.N22_1GivenSigmaPull
import IGBlueprint.Lib.N22_1ReverseExitCertificates
import IGBlueprint.Lib.N22_1ReverseExitGiven
import IGBlueprint.Lib.N22_1FixedSeamKernels
import IGBlueprint.Lib.N22_1ProperFieldMarginal
import IGBlueprint.Lib.N22_1ReverseObservationTilt
import IGBlueprint.Lib.N22_1GivenResampleMarginal
import IGBlueprint.Lib.N22_1AeMapSourceSigma
import IGBlueprint.Lib.N22_1ResampleRetainsObservation
import IGBlueprint.Lib.GivenOutput

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

/-- Reverse an arbitrary proper compact-exit prescription to a genuine
absolute unpinned intensity with the same stopped rays and exact plane
field marginal. -/
theorem reverse_absolute_exit_retained {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {p : Seed} {U V O : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    ∃ S : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S ∧
      S.map Prod.snd=(P.prod volume).map (model 1 h) ∧
      Equivalent (S.map Prod.fst) (J.map Prod.fst) ∧
      let W := ((P.prod volume).map (model 1 h)).map (restrictDist G.A)
      let Q := (gffLaw U m).map (restrictDist G.A)
      let d : Fld G.A→ℝ≥0∞ := ((Q.map (restrictDist G.Y)).rnDeriv (W.map (restrictDist G.Y)))∘restrictDist G.Y
      (S.map (fun z=>(z.1,restrictDist G.A z.2))).withDensity (d∘Prod.snd)=
        J.map (fun z=>(z.1,restrictDist G.A z.2)) := by
  letI := hJ.1.1
  have hUne : (points U).Nonempty := ⟨0,hU.2.2.1⟩
  have hKne : (closure (points V)).Nonempty := ⟨0,subset_closure hV.1⟩
  have hJc := exit_continuous hJ
  obtain ⟨Lw,hLw,Lp,hLp,hLwG,hLpG⟩ := exists_fixed_seam_kernels hh.1 G hU.1.2 hU.2.2.2.2
  letI := hLw
  letI := hLp
  let W₀ := (P.prod volume).map (model 1 h)
  let P₀ := gffLaw U m
  have hm : LocallyIntegrableOn m (points U) := (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  letI : IsProbabilityMeasure P₀ := isProbabilityMeasure_gffLaw hU.1.2 hm
  have hField : J.map Prod.snd=P₀ := proper_field_marginal hm hU.1.2 hJ.1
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
  let E (x : ExitPair U) : PlaneCode×Fld U := (encodePlane x.1,x.2)
  let D (x : PlaneCode×Fld U) : ExitPair U := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let B := J.map E
  have hBD : B.map D=J := by
    have hDE : D∘E=ᵐ[J] id := hJc.mono fun x hx=>by
      change (decodePlane (encodePlane x.1),x.2)=x
      exact Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hD hE,Measure.map_congr hDE,Measure.map_id]
  haveI : IsProbabilityMeasure B := inferInstance
  let R (z : PlaneCode×Fld U) := (D z).1
  let F (z : PlaneCode×Fld U) := restrictDist G.A (D z).2
  have hR : Measurable R := measurable_fst.comp hD
  have hF : Measurable F := (measurable_restrictDist G.A).comp (measurable_snd.comp hD)
  have hBc : ∀ᵐ z∂B,R z∈planeCont := ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hJc)
  have hObs : B.map F=Q := by
    change B.map ((restrictDist G.A∘Prod.snd)∘D)=Q
    rw [←Measure.map_map ((measurable_restrictDist G.A).comp measurable_snd) hD,hBD,
      ←Measure.map_map (measurable_restrictDist G.A) measurable_snd,hField]
  have hBRay : B.map R=J.map Prod.fst := by
    change B.map (Prod.fst∘D)=_
    rw [←Measure.map_map measurable_fst hD,hBD]
  have hRayGeom : ∀ᵐ e∂J.map Prod.fst,e∈planeCont ∧ e.stoppedAt V := by
    rw [←hBRay]
    exact ae_map_continuous_ray_sigmaFinite hR.aemeasurable hBc
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ (hJc.and (hJ.2.1.mono fun x hx=>hx.1))))
  let τ₀ (e : PlaneRay) := min 0 (e.exitTime V)
  have hτ₀ : exitStop V J τ₀ := ⟨exit_clock_recordStop hRayGeom 0,ae_of_all _ fun _=>min_le_right _ _⟩
  obtain ⟨_,_,_,K₀,_,_,hCert₀⟩ := reverse_exit_certificates hh G hV hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hJ hτ₀
  obtain ⟨x,hx⟩ := hCert₀.exists
  have hLwFull : Given W₀ (restrictDist G.A) id (G.planeGlue Lw) := hx.1
  have hRN : Q.rnDeriv W=ᵐ[W] d := hx.2.2.1
  have hRNQ : Q.rnDeriv W=ᵐ[Q] d := hEq.1.ae_le hRN
  have hRNB : Q.rnDeriv W=ᵐ[B.map F] d := hObs.symm ▸ hRNQ
  have hDensity : (fun x=>(d (F x))⁻¹)=ᵐ[B] (fun x=>(Q.rnDeriv W (F x))⁻¹) :=
    (ae_of_ae_map hF.aemeasurable hRNB).mono fun x hx=>congrArg Inv.inv hx.symm
  let T := B.withDensity ((fun y=>(d y)⁻¹)∘F)
  have hTeq : T=B.withDensity ((fun y=>(Q.rnDeriv W y)⁻¹)∘F) := withDensity_congr_ae hDensity
  obtain ⟨hT,hTEq,hTmap⟩ := reverse_observation_tilt hF (show Equivalent (B.map F) W from hObs.symm ▸ hEq)
  rw [hObs,←hTeq] at hT hTEq hTmap
  letI := hT
  let Jraw := T ⊗ₘ (G.planeGlue Lw).comap F hF
  let I (z : (PlaneCode×Fld U)×PlaneField) : PlaneRay×PlaneField := (R z.1,z.2)
  let S := Jraw.map I
  have hIm : Measurable I := (hR.comp measurable_fst).prodMk measurable_snd
  have hSfield : S.map Prod.snd=W₀ := by
    rw [Measure.map_map measurable_snd hIm]
    exact given_resample_marginal hF (measurable_restrictDist G.A) (G.planeGlue Lw) hLwFull hTmap
  haveI : SigmaFinite W₀ := sigmaFinite_unpinned_model hh.1.measurable mass_entrancePlaneAnchor
  haveI : SigmaFinite S := by apply SigmaFinite.of_map _ measurable_snd.aemeasurable;rw [hSfield];infer_instance
  have hSfst : Jraw.map Prod.fst=T := Measure.fst_compProd _ _
  haveI : SigmaFinite Jraw := by apply SigmaFinite.of_map _ measurable_fst.aemeasurable;rw [hSfst];infer_instance
  have hSRay : S.map Prod.fst=T.map R := by
    rw [Measure.map_map measurable_fst hIm]
    change Jraw.map (R∘Prod.fst)=_
    rw [←Measure.map_map hR measurable_fst,hSfst]
  have hRayEq : Equivalent (S.map Prod.fst) (J.map Prod.fst) := by
    rw [hSRay,←hBRay]
    exact ⟨hTEq.1.map hR,hTEq.2.map hR⟩
  have hLift {q : ExitPair U→Prop} (hq : ∀ᵐ x∂J,q x) :
      ∀ᵐ z∂Jraw,q (D z.1) := ae_of_ae_map measurable_fst.aemeasurable
        (hSfst.symm ▸ hTEq.1.ae_le (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hq)))
  have hIc : ∀ᵐ z∂Jraw,(I z).1∈planeCont := hLift hJc
  have hSgeo : ∀ᵐ x∂S,x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
      (p.ρ=0→x.1.passiveTo (x.1.exitTime V)) :=
    ae_map_continuous_pair_sigmaFinite hIm.aemeasurable hIc (hLift hJ.2.1)
  have hRet : ∀ᵐ z∂Jraw,restrictDist G.A z.2=F z.1 :=
    resample_retains_observation hF (measurable_restrictDist G.A) hTmap (G.planeGlue Lw) hLwFull
  let A₀ (z : ExitPair U) := (z.1,restrictDist G.A z.2)
  let A₁ (z : PlaneRay×PlaneField) := (z.1,restrictDist G.A z.2)
  have hA₀ : Measurable A₀ := measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hA₁ : Measurable A₁ := measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  let Jr := J.map A₀
  have hBr : B.map (fun z=>(R z,F z))=Jr := by
    change B.map (A₀∘D)=_
    rw [←Measure.map_map hA₀ hD,hBD]
  have hSr : S.map A₁=T.map (fun z=>(R z,F z)) := by
    rw [Measure.map_map hA₁ hIm]
    have he : A₁∘I=ᵐ[Jraw] (fun z=>(R z.1,F z.1)) := hRet.mono fun z hz=>by
      change (R z.1,restrictDist G.A z.2)=(R z.1,F z.1)
      exact Prod.ext rfl hz
    rw [Measure.map_congr he]
    change Jraw.map ((fun z=>(R z,F z))∘Prod.fst)=_
    rw [←Measure.map_map (hR.prodMk hF) measurable_fst,hSfst]
  have hSr' : S.map A₁=Jr.withDensity ((fun y=>(d y)⁻¹)∘Prod.snd) := by
    rw [hSr]
    change (B.withDensity (((fun y=>(d y)⁻¹)∘Prod.snd)∘fun z=>(R z,F z))).map (fun z=>(R z,F z))=_
    have hInv : Measurable ((fun y : Fld G.A=>(d y)⁻¹)∘(Prod.snd : PlaneRay×Fld G.A→Fld G.A)) := hd.inv.comp measurable_snd
    rw [map_withDensity_read (P:=B) (hR.prodMk hF) hInv,hBr]
  have hPos : ∀ᵐ y∂Q,d y≠0 := by
    apply hEq.1.ae_le
    filter_upwards [hRN,Measure.rnDeriv_pos' hEq.2] with y hy hz
    rw [←hy]
    exact hz.ne'
  have hTop : ∀ᵐ y∂Q,d y≠∞ := by
    apply hEq.1.ae_le
    filter_upwards [hRN,Measure.rnDeriv_lt_top Q W] with y hy hz
    rw [←hy]
    exact hz.ne
  have hJrQ : Jr.map Prod.snd=Q := by
    rw [show Jr=J.map A₀ from rfl,Measure.map_map measurable_snd hA₀]
    change J.map (restrictDist G.A∘Prod.snd)=_
    rw [←Measure.map_map (measurable_restrictDist G.A) measurable_snd,hField]
  have hJrPos : ∀ᵐ z∂Jr,(d z.2)⁻¹≠0 :=
    ae_of_ae_map measurable_snd.aemeasurable (hJrQ.symm ▸ hTop.mono fun _ hz=>ENNReal.inv_ne_zero.2 hz)
  have hJrTop : ∀ᵐ z∂Jr,(d z.2)⁻¹≠∞ :=
    ae_of_ae_map measurable_snd.aemeasurable (hJrQ.symm ▸ hPos.mono fun _ hz=>ENNReal.inv_ne_top.2 hz)
  have hRecover : (S.map A₁).withDensity (d∘Prod.snd)=Jr := by
    rw [hSr']
    have hInv : Measurable ((fun y : Fld G.A=>(d y)⁻¹)∘(Prod.snd : PlaneRay×Fld G.A→Fld G.A)) := hd.inv.comp measurable_snd
    have he := withDensity_inv_same hInv hJrPos hJrTop
    change (Jr.withDensity ((fun y=>(d y)⁻¹)∘Prod.snd)).withDensity (fun z=>(d z.2))=Jr
    simpa only [Function.comp_apply,inv_inv] using he
  refine ⟨S,⟨inferInstance,hSgeo,?_⟩,hSfield,hRayEq,hRecover⟩
  intro τ hτ hbound
  have hRayBound : ∀ᵐ e∂S.map Prod.fst,τ e≤e.exitTime V := by
    rw [Measure.map_map measurable_fst hIm]
    exact ae_map_continuous_ray_sigmaFinite (hR.comp measurable_fst).aemeasurable hIc
      (ae_of_ae_map hIm.aemeasurable hbound)
  have hJbound : ∀ᵐ x∂J,τ x.1≤x.1.exitTime V :=
    ae_of_ae_map measurable_fst.aemeasurable (hRayEq.2.ae_le hRayBound)
  obtain ⟨H,hH,hHR,K,hK,hGiven,hCert⟩ := reverse_exit_certificates hh G hV hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hJ
    ⟨recordStop_mono_ac hRayEq.2 hτ,hJbound⟩
  letI := hK
  have hGivenB := given_sigmaFinite_pull hD hH measurable_snd K (hBD.symm ▸ hGiven)
  let K' := K.map (restrictDist G.A)
  letI : IsMarkovKernel K' := Kernel.IsMarkovKernel.map _ (measurable_restrictDist G.A)
  have hGivenB' := N20_0.given_kernel_congr
    (N29_2.given_comp_output hGivenB (measurable_restrictDist G.A))
    (ae_of_all _ fun z=>(Kernel.map_apply K (measurable_restrictDist G.A) z).symm)
  have hHR' : H=ᵐ[B.map D] (fun x : ExitPair U=>(τ x.1,x.1.absolute (τ x.1))) := hBD.symm ▸ hHR
  have hObsH : H∘D=ᵐ[B] fun x=>(τ (R x),(R x).absolute (τ (R x))) :=
    ae_of_ae_map hD.aemeasurable hHR'
  have hPath : ∀ᵐ x∂B,∃ W₁ : Measure PlaneField,IsProbabilityMeasure W₁ ∧
      Given W₁ (restrictDist G.A) id (G.planeGlue Lw) ∧
      (∃ M : PlaneField,(R x).hasBanks p (τ (R x)) ∧ Represents M ((R x).outside (τ (R x))) ((R x).mean p (τ (R x))) ∧
        ∀ φ : PlaneTest,W₁.map (fun g=>g φ)=gaussianReal (M φ) (greenCov ((R x).outside (τ (R x))) φ φ).toNNReal) ∧
      ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ (K' ((H∘D) x)).withDensity (fun y=>(d y)⁻¹)=c • W₁.map (restrictDist G.A) := by
    filter_upwards [ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hCert)] with x hx
    obtain ⟨_,_,_,W₁,hW₁,hL₁,hM,c,hc0,hct,hSeam⟩ := hx
    exact ⟨W₁,hW₁,hL₁,hM,c,hc0,hct,by
      rw [show K'=K.map (restrictDist G.A) from rfl,Kernel.map_apply _ (measurable_restrictDist G.A)]
      exact hSeam⟩
  exact reverse_exit_given_of_seam hR hBc hF (hH.comp hD) hGivenB' (G.planeGlue Lw) hd.inv hObsH hPath hT inferInstance hτ.1

/-- Reverse an arbitrary proper compact-exit prescription to a genuine
absolute unpinned intensity with the same stopped rays and exact plane
field marginal. -/
theorem reverse_absolute_exit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {p : Seed} {U V O : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    ∃ S : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S ∧
      S.map Prod.snd=(P.prod volume).map (model 1 h) ∧
      Equivalent (S.map Prod.fst) (J.map Prod.fst) := by
  obtain ⟨S,hS,hField,hRay,_⟩ := reverse_absolute_exit_retained hh hU hV G hJ
  exact ⟨S,hS,hField,hRay⟩

end IGBlueprint.Lib.N22_1
