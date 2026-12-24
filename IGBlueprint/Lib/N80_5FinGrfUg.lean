import IGBlueprint.Lib.N80_5FinGrfUd
import IGBlueprint.Lib.N80_5FinGrfUe
import IGBlueprint.Lib.N80_5FinGrfUf

/-! # Node 80.5: `TransferE` and `ExteriorRayUniqueE` (7 of 7)

The theorems of `N80_5FinJnEru5` (other group, `80.5/ExteriorRayUnique.lean`), for `ExteriorPrescriptionE`: the seam is that
of the filled trace (`hullOf`), and no banks are used. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N22_1.Ext.E

open LQGMetric InteractingSLE.GFF

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

open IGBlueprint.Root80_5 IGBlueprint.Lib.N80_5FinGrf

theorem transferE : TransferE := by
  intro Ω _ P _ h hh p U V m hU hV K hK hKc hKU hc G
  have hUne : (points U).Nonempty := ⟨0,hU.2.2.1⟩
  have hKne : K.Nonempty := ⟨0,hKc (subset_closure hV.1)⟩
  obtain ⟨Lw,hLw,Lp,hLp,hLwG,hLpG⟩ := exists_fixed_seam_kernels hh.1 G hU.1.2 hU.2.2.2.2
  letI := hLw
  letI := hLp
  let W₀ := (P.prod volume).map (model 1 h)
  let P₀ := gffLaw U m
  have hm : LocallyIntegrableOn m (points U) := (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  letI : IsProbabilityMeasure P₀ := isProbabilityMeasure_gffLaw hU.1.2 hm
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
  let dY : Fld G.Y→ℝ≥0∞ := (Q.map (restrictDist G.Y)).rnDeriv (W.map (restrictDist G.Y))
  refine ⟨dY,Measure.measurable_rnDeriv _ _,fun J hJ=>?_⟩
  letI := hJ.1.1
  have hJc := continuous_exteriorE hJ
  have hField : J.map Prod.snd=P₀ := proper_field_marginal hm hU.1.2 hJ.1
  let d : Fld G.A→ℝ≥0∞ := dY∘restrictDist G.Y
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
  haveI : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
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
  obtain ⟨_,_,_,K₀,_,_,hCert₀⟩ := certificates_ext hh hK G hV hKc hKU hc hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hJ hτ₀
  obtain ⟨x,hx⟩ := hCert₀.exists
  have hLwFull : Given W₀ (restrictDist G.A) id (G.planeGlue Lw) := hx.1
  have hRN : Q.rnDeriv W=ᵐ[W] d := hx.2.1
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
  have hr := G.pos
  have hΘ : (cthickening (4*G.r) K)ᶜ⊆Kᶜ := compl_subset_compl.2 (self_subset_cthickening K)
  refine ⟨S,⟨inferInstance,hSgeo,?_⟩,hSfield,?_⟩
  swap
  · let g : PlaneRay×Fld G.A→PlaneRay×Fld G.Y := fun z=>(z.1,restrictDist G.Y z.2)
    have hg : Measurable g := measurable_fst.prodMk ((measurable_restrictDist G.Y).comp measurable_snd)
    have hco (z : Fld U) : restrictDist G.Y (restrictDist G.A z)=restrictDist G.Y z :=
      InteractingSLE.GFF.restrictDist_restrictDist G.Y_A G.A_U z
    have hco' (z : PlaneField) : restrictDist G.Y (restrictDist G.A z)=restrictDist G.Y z :=
      InteractingSLE.GFF.restrictDist_restrictDist G.Y_A le_top z
    have h1 : (S.map A₁).map g=S.map (fun z=>(z.1,restrictDist G.Y z.2)) := by
      rw [Measure.map_map hg hA₁]
      exact congrArg (fun f=>S.map f) (funext fun z=>Prod.ext rfl (hco' z.2))
    have h2 : Jr.map g=J.map (fun z=>(z.1,restrictDist G.Y z.2)) := by
      rw [show Jr=J.map A₀ from rfl,Measure.map_map hg hA₀]
      exact congrArg (fun f=>J.map f) (funext fun z=>Prod.ext rfl (hco z.2))
    rw [←h1,←h2,←hRecover,←map_withDensity_read hg
      ((Measure.measurable_rnDeriv _ _).comp measurable_snd)]
    rfl
  intro τ hτ hbound
  have hRayBound : ∀ᵐ e∂S.map Prod.fst,τ e≤e.exitTime V := by
    rw [Measure.map_map measurable_fst hIm]
    exact ae_map_continuous_ray_sigmaFinite (hR.comp measurable_fst).aemeasurable hIc
      (ae_of_ae_map hIm.aemeasurable hbound)
  have hJbound : ∀ᵐ x∂J,τ x.1≤x.1.exitTime V :=
    ae_of_ae_map measurable_fst.aemeasurable (hRayEq.2.ae_le hRayBound)
  obtain ⟨H,hH,hHR,KK,hKK,hGiven,hCert⟩ := certificates_ext hh hK G hV hKc hKU hc hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hJ
    (τ:=τ) ⟨recordStop_mono_ac hRayEq.2 hτ,hJbound⟩
  letI := hKK
  have hGivenB := given_sigmaFinite_pull hD hH measurable_snd KK (hBD.symm ▸ hGiven)
  let K' := KK.map (restrictDist G.A)
  letI : IsMarkovKernel K' := Kernel.IsMarkovKernel.map _ (measurable_restrictDist G.A)
  have hGivenB' := N20_0.given_kernel_congr
    (N29_2.given_comp_output hGivenB (measurable_restrictDist G.A))
    (ae_of_all _ fun z=>(Kernel.map_apply KK (measurable_restrictDist G.A) z).symm)
  have hHR' : H=ᵐ[B.map D] (fun x : ExitPair U=>(τ x.1,x.1.absolute (τ x.1))) := hBD.symm ▸ hHR
  have hObsH : H∘D=ᵐ[B] fun x=>(τ (R x),(R x).absolute (τ (R x))) :=
    ae_of_ae_map hD.aemeasurable hHR'
  have hPath : ∀ᵐ x∂B,∃ W₁ : Measure PlaneField,IsProbabilityMeasure W₁ ∧
      Given W₁ (restrictDist G.A) id (G.planeGlue Lw) ∧
      (∃ M : PlaneField,True ∧ Represents M ((R x).exterior (τ (R x))) ((R x).extMean p (τ (R x))) ∧
        ∀ φ : PlaneTest,tsupport φ⊆Kᶜ→
          W₁.map (fun g=>g φ)=gaussianReal (M φ) (greenCov ((R x).outside (τ (R x))) φ φ).toNNReal) ∧
      ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ (K' ((H∘D) x)).withDensity (fun y=>(d y)⁻¹)=c • W₁.map (restrictDist G.A) := by
    filter_upwards [ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hCert)] with x hx
    obtain ⟨_,_,W₁,hW₁,hL₁,hM,c,hc0,hct,hSeam⟩ := hx
    exact ⟨W₁,hW₁,hL₁,hM,c,hc0,hct,by
      rw [show K'=KK.map (restrictDist G.A) from rfl,Kernel.map_apply _ (measurable_restrictDist G.A)]
      exact hSeam⟩
  have hTr : ∀ᵐ x∂B,(R x).trace (τ (R x))⊆K := by
    refine ae_of_ae_map (p:=fun y : ExitPair U=>y.1.trace (τ y.1)⊆K) hD.aemeasurable (hBD.symm ▸ ?_)
    filter_upwards [hJ.2.1,hJbound] with y hy hb
    exact (stopped_trace_subset_closure hV.1 hy.1 hy.2.1 hb).trans hKc
  have hψI : tsupport (fun z=>1-G.I.ψ z)⊆Kᶜ :=
    G.I.ψcomplement.trans (compl_subset_compl.2 (self_subset_cthickening K))
  have hone : ∀ z∈(cthickening (4*G.r) K)ᶜ,1-G.I.ψ z=1 := by
    intro z hz
    have h0 : G.I.ψ z=0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      have h3 := G.I.Binner (G.I.ψside hs)
      exact hz (thickening_subset_cthickening_of_le (by linarith) K h3)
    rw [h0,sub_zero]
  exact given_of_seam_ext (K:=K) hK (contDiff_const.sub G.I.ψsmooth) hψI hΘ hone hR hBc hF (hH.comp hD)
    hGivenB' (G.planeGlue Lw) hd.inv hc hTr hObsH hPath hT inferInstance hτ.1

/-- **`ExteriorRayUniqueE`.** -/
theorem exteriorRayUniqueE : ExteriorRayUniqueE := by
  intro p hp U V m hpd hV ⟨K, hK, hVK, hKU, hKc⟩ J J₀ hJ hJ₀
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  have hKne : K.Nonempty := ⟨0, hVK (subset_closure hV.1)⟩
  obtain ⟨G⟩ := exists_exit_seam_setup hK hKne hKU (le_rfl : U ≤ U)
  obtain ⟨d, hd, hS⟩ := transferE hh hpd hV hK hVK hKU hKc.isPreconnected G
  obtain ⟨S, hS1, hSf, hSr⟩ := hS J hJ
  obtain ⟨S₀, hS2, hS0f, hS0r⟩ := hS J₀ (exteriorE_of_exit p hpd.2.2.2.2 hJ₀)
  have hr := G.pos
  have hfar : ∃ R : ℝ, {z : ℂ | R<‖z‖} ⊆ (cthickening (4*G.r) K)ᶜ := by
    obtain ⟨R, hR⟩ := (hK.cthickening (r:=4*G.r)).isBounded.subset_closedBall (0:ℂ)
    refine ⟨R, fun z hz hzK => ?_⟩
    have := hR hzK
    rw [mem_closedBall, dist_zero_right] at this
    exact absurd hz (not_lt.2 this)
  have hY : points G.Y ⊆ (cthickening (4*G.r) K)ᶜ := by
    intro z hz hzK
    exact hz.2 (cthickening_mono (by linarith) K hzK)
  have h0 : (0:ℂ) ∉ points G.Y := fun hz =>
    hz.2 (self_subset_cthickening K (hVK (subset_closure hV.1)))
  have he := uniqueExt hh.1 hp hV _ hfar S S₀ hS1 hS2 hSf hS0f G.Y hY h0
  have h3 : J.map (fun z=>(z.1,restrictDist G.Y z.2)) = J₀.map (fun z=>(z.1,restrictDist G.Y z.2)) := by
    rw [← hSr, ← hS0r, he]
  have hpair : Measurable (fun z : ExitPair U => (z.1,restrictDist G.Y z.2)) :=
    measurable_fst.prodMk ((measurable_restrictDist G.Y).comp measurable_snd)
  have h4 : J.map Prod.fst = J₀.map Prod.fst := by
    have h5 := congrArg (Measure.map Prod.fst) h3
    rw [Measure.map_map measurable_fst hpair, Measure.map_map measurable_fst hpair] at h5
    exact h5
  have hQ : Measurable rayQ := Measurable.of_eval fun r => (measurable_pi_apply _).comp N20_0.measurable_planeη
  change J.map (rayQ ∘ Prod.fst) = J₀.map (rayQ ∘ Prod.fst)
  rw [← Measure.map_map hQ measurable_fst, ← Measure.map_map hQ measurable_fst, h4]

end IGBlueprint.Lib.N22_1.Ext.E

end
