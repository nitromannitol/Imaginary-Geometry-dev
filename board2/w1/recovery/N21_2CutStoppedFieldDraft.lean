import IGBlueprint.Lib.N21_2ConditionalFiber
import IGBlueprint.Lib.N21_2ConditionalGaussianAll
import IGBlueprint.Lib.N21_2EarlierRecordRead
import IGBlueprint.Lib.N21_2CutBanks

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 RMk LQGMetric

theorem measurableSet_prob_eq {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] {F G : X→Measure Y}
    (hF : Measurable F) (hG : Measurable G) (hP : ∀ x,IsProbabilityMeasure (F x)) :
    MeasurableSet {x|F x=G x} := by
  rw [show {x|F x=G x}=⋂ i : Finset ℕ,{x|F x (AeFactor.piGen Y i)=G x (AeFactor.piGen Y i)} from by
    ext x
    simp only [mem_iInter,mem_setOf_eq]
    letI := hP x
    exact ⟨fun h i=>congrArg (fun μ : Measure Y=>μ (AeFactor.piGen Y i)) h, AeFactor.ext_piGen⟩]
  exact MeasurableSet.iInter fun i=>measurableSet_eq_fun
    ((Measure.measurable_coe (AeFactor.measurableSet_piGen i)).comp hF)
    ((Measure.measurable_coe (AeFactor.measurableSet_piGen i)).comp hG)

/-- Conditional disk field at a clipped plane record stop, with one
Borel conditional kernel and exact mean and covariance at every test. -/
theorem exists_plane_cut_stopped_field (p : Seed) (hp : p.good) (s : ℝ)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    {A : ((ℝ×ℝ)×Radial)×ℝ≥0→DiskField} (hA : Measurable A)
    (hStop : ∀ {w v : ℝ},w-v∈Icc 0 (2*π) →
        ∀ τ : Radial→ℝ≥0,RationalRecordStop (radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ)) τ →
        let a := CircleWord.reciprocal w v p.ρ
        GreenGiven (L a) (readSigma (L a) (fun x : DiskPair=>x.1.record a (τ x.1))) Prod.snd
          (fun x=>A (((w,v),x.1),τ x.1)) (fun x=>x.1.residual (τ x.1)))
    {E : Set ((ℝ×ℝ)×Radial)} (hE : MeasurableSet E)
    (hAE : ∀ {w v : ℝ},w-v∈Icc 0 (2*π) →
        ∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ),((w,v),r)∈E)
    {Q : Measure (PlaneRay×DiskField)} [IsProbabilityMeasure Q]
    (hQ : Q.map Prod.fst=p.rayLaw)
    (hG : Given Q (fun x=>x.1.record p.ρ s) (fun x=>(x.1.inward s,x.2)) (fun z=>L z.2.2))
    {τ : PlaneRay→ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ) :
    ∃ K : Kernel CutRec DiskField,IsMarkovKernel K ∧
      Given Q (fun x=>x.1.record p.ρ (s+(τ x.1-s).toNNReal)) Prod.snd K ∧
      (∀ᵐ x∂Q,let t := (τ x.1-s).toNNReal
        let u := (x.1.w s,x.1.v s)
        let r := x.1.inward s
        (u,r)∈E ∧ r.valid ∧ r.life=⊤ ∧ r∈RadTransfer.Cont ∧
        ∀ φ : DiskTest,(K (x.1.record p.ρ (s+t))).map (fun g=>g φ)=
          gaussianReal (A ((u,r),t) φ) (greenCov (r.residual t) φ φ).toNNReal) := by
  let F (x : PlaneRay×DiskField) := x.1.record p.ρ s
  let G (x : PlaneRay×DiskField) := (x.1.inward s,x.2)
  let U (x : PlaneRay×DiskField) := (F x,G x)
  let μ := Q.map F
  have hU : AEMeasurable U Q := hG.1.prodMk hG.2.1
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hG.1).2 inferInstance
  obtain ⟨κ,hκ,hκL,hlaw⟩ := N1_1.map_pair_eq_compProd hG
  letI := hκ
  obtain ⟨T,hTm,hT,hFib⟩ := exists_plane_stop_fiber p hp s hQ hτ hG.1 hG.2.1 hlaw
  obtain ⟨R,hRm,hR⟩ := exists_later_record_eval p hp s
  obtain ⟨I,hIm,hI⟩ := exists_earlier_record_read p hp s
  let a₀ := CircleWord.reciprocal 0 0 p.ρ
  let t (z : CutRec×DiskPair) := T (z.1,z.2.1)
  have htm : Measurable t := hTm.comp (measurable_fst.prodMk measurable_snd.fst)
  let D (z : CutRec×DiskPair) : RadialRecordCode :=
    recordCode ((decodeRadial (encodeRadial z.2.1)).record a₀ (t z))
  have hDm : Measurable D := measurable_recordCode.comp ((measurable_record_eval _).comp
    ((measurable_encodeRadial.comp measurable_snd.fst).prodMk htm))
  letI : StandardBorelSpace RadialRecordCode := StandardBorelSpace.prod
  obtain ⟨K₀,hK₀,hKGiven,hSec⟩ := exists_conditional_fiber κ hDm measurable_snd.snd
  letI := hK₀
  let W (z : CutRec×DiskPair) := (z.1,D z)
  have hWm : Measurable W := measurable_fst.prodMk hDm
  let S (z : CutRec×RadialRecordCode) : CutRec := R ((encodePlanePast z.1.2.1,z.2.2),z.2.1)
  have hSm : Measurable S := hRm.comp (((measurable_encodePlanePast.comp measurable_fst.snd.fst).prodMk measurable_snd.snd).prodMk measurable_snd.fst)
  let B (z : CutRec) := ((I z).1,recordCode (I z).2)
  have hBm : Measurable B := hIm.fst.prodMk (measurable_recordCode.comp hIm.snd)
  let K := K₀.comap B hBm
  letI : IsMarkovKernel K := Kernel.IsMarkovKernel.comap _ _
  let H (x : PlaneRay×DiskField) := x.1.record p.ρ (s+(τ x.1-s).toNNReal)
  let tQ (x : PlaneRay×DiskField) := (τ x.1-s).toNNReal
  have hT' : ∀ᵐ x∂Q,t (U x)=tQ x := hT
  have hPL := rayLaw_planeLaw p hp
  have hGen : ∀ᵐ x∂Q,x.1.generated ∧ Continuous x.1.X ∧ x.1.normalized :=
    ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hPL.2.1)
  have hC : ∀ᵐ x∂Q,(x.1.inward s)∈RadTransfer.Cont := by
    filter_upwards [hGen] with x hx
    have hc := N20_0.continuous_of_generated hx.1
    have hw : Continuous (x.1.inward s).W := inward_continuous_W hx.1 s
    refine ⟨hw,fun i=>?_⟩
    by_cases hi : i=0
    · subst i;exact hw.sub (hx.2.1.comp (continuous_const.add NNReal.continuous_coe))
    · simp only [PlaneRay.inward,if_neg hi];exact continuous_const
  have hD : ∀ᵐ x∂Q,D (U x)=recordCode (radialCutRecord p (tQ x) (x.1.inward s)) := by
    filter_upwards [hC,hT'] with x hc ht
    unfold D radialCutRecord
    rw [decodeRadial_encode hc,ht]
  have hH : ∀ᵐ x∂Q,S (W (U x))=H x := by
    filter_upwards [hD,ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hR)] with x hx hr
    change R ((encodePlanePast (x.1.past s),(D (U x)).2),(D (U x)).1)=_
    rw [hx]
    exact hr (tQ x)
  have hBack : ∀ᵐ x∂Q,B (H x)=W (U x) := by
    filter_upwards [hD,ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hI)] with x hx hi
    unfold B H
    rw [hi]
    exact Prod.ext rfl hx.symm
  have hMixed : Given (μ ⊗ₘ κ) W (fun z=>z.2.2) K₀ :=
    given_compProd_mix hWm measurable_snd.snd K₀ (ae_of_all _ hKGiven)
  have hGiven : Given Q (W ∘ U) Prod.snd K₀ := by
    change Given Q (W ∘ U) ((fun z : CutRec×DiskPair=>z.2.2) ∘ U) K₀
    apply given_pullback hU K₀
    rwa [hlaw]
  have hEqK : ∀ᵐ z∂Q.map (W ∘ U), (K₀ z).map id=K (S z) := by
    have hm : MeasurableSet {z : CutRec×RadialRecordCode | (K₀ z).map id=K (S z)} :=
      measurableSet_prob_eq ((Measure.measurable_map id measurable_id).comp K₀.measurable) (K.measurable.comp hSm) (fun z=>by rw [Measure.map_id];infer_instance)
    apply (ae_map_iff hGiven.1 hm).2
    filter_upwards [hH,hBack] with x hx hb
    change (K₀ (W (U x))).map id=K (S (W (U x)))
    rw [Measure.map_id,hx,show K (H x)=K₀ (B (H x)) from Kernel.comap_apply _ _ _,hb]
  have hG' : Given Q H Prod.snd K := by
    apply RMk.given_congr (given_recode hGiven hSm measurable_snd K hEqK)
    · exact hH
    · exact ae_of_all _ fun _=>rfl
  let u (z : CutRec) : ℝ×ℝ := (-((z.2.1 s).1.arg),-((z.2.1 s).1.arg)-(z.2.1 s).2.1)
  have hum : Measurable u := by
    have h : Measurable (fun z : CutRec=>z.2.1 s) := (measurable_pi_apply s).comp measurable_snd.fst
    have hw := (Complex.measurable_arg.comp h.fst).neg
    exact hw.prodMk (hw.sub h.snd.fst)
  have huQ (x : PlaneRay×DiskField) : u (F x)=(x.1.w s,x.1.v s) := by
    simp [u,F,PlaneRay.record,PlaneRay.past,PlaneRay.w,PlaneRay.v,fracTurn]
  have hOld : ∀ᵐ z∂μ,z.2.2=CircleWord.reciprocal (u z).1 (u z).2 p.ρ ∧ (u z).1-(u z).2∈Icc 0 (2*π) := by
    apply (ae_map_iff hG.1 ((measurableSet_word_eq measurable_snd.snd ((measurable_reciprocal p.ρ).comp hum)).inter ((hum.fst.sub hum.snd) measurableSet_Icc))).2
    filter_upwards [hGen] with x hx
    refine ⟨(recordWordAt_eq p x.1 s).symm,?_⟩
    change (u (F x)).1-(u (F x)).2∈Icc 0 (2*π)
    rw [huQ]
    simpa [PlaneRay.v,fullTurn] using ((hx.1 s).2.2.2 s le_rfl).1
  let V (z : CutRec×DiskPair) := (u z.1,z.2.1)
  have hVm : Measurable V := (hum.comp measurable_fst).prodMk measurable_snd.fst
  let good (z : CutRec×DiskPair) := V z∈E ∧ radialValidityEvent 1 z.2.1 ∧ z.2.1∈RadTransfer.Cont ∧ z.2.1.life=⊤
  have hgood : MeasurableSet {z | good z} :=
    (hVm hE).inter ((measurable_snd.fst (measurableSet_setOfPred.2 (measurable_radialValidityEvent 1))).inter
      ((measurable_snd.fst RadTransfer.measurableSet_cont).inter
        (measurableSet_eq_fun (OneUnique.measurable_life.comp measurable_snd.fst) measurable_const)))
  let goodG (z : CutRec×DiskPair) := ∀ c : CoordJ,let φ := comb dWin c
      (K₀ (W z)).map (fun g=>g φ)=gaussianReal (A (V z,t z) φ)
        (diskRecordCov φ φ (decodeRecordCode a₀ (D z))).toNNReal
  have hgoodG : MeasurableSet {z|goodG z} := by
    unfold goodG
    simp only [Set.setOf_forall]

    apply MeasurableSet.iInter
    intro c
    apply measurableSet_prob_eq ((Measure.measurable_map _ (measurable_distOn_apply _)).comp (K₀.measurable.comp hWm))
      (measurable_gaussianReal.comp (((measurable_distOn_apply _).comp (hA.comp (hVm.prodMk htm))).prodMk
        (measurable_real_toNNReal.comp ((measurable_diskRecordCov _ _).comp ((measurable_decodeRecordCode _).comp hDm)))))
    intro z
    change IsProbabilityMeasure ((K₀ (W z)).map (fun g=>g (comb dWin c)))
    exact (Measure.isProbabilityMeasure_map_iff (measurable_distOn_apply _).aemeasurable).2 inferInstance
  have hGood : ∀ᵐ z∂μ ⊗ₘ κ,good z ∧ goodG z := by
    apply (Measure.ae_compProd_iff (hgood.inter hgoodG)).2
    filter_upwards [hOld,hκL,hFib] with z hz hk hTz
    let a := CircleWord.reciprocal (u z).1 (u z).2 p.ρ
    have ha : a.ordered := reciprocal_ordered hz.2
    have he : (κ z).map Prod.fst=radial p.q (p.b/Real.sqrt p.q) a := by rw [hk,hz.1];exact (hL.2 _ ha).1.1
    have hκz : κ z=L a := hk.trans (congrArg L hz.1)
    have hcR := ae_reciprocal_cont_live p hp hz.2
    rw [neg_seed_μ] at hcR
    have hvR := ae_radialValidityEvent (μ:=p.b/Real.sqrt p.q) hp.1 ha
    have hAll : ∀ᵐ r∂(κ z).map Prod.fst,(u z,r)∈E ∧ radialValidityEvent 1 r ∧ r∈RadTransfer.Cont ∧ r.life=⊤ := by
      rw [he]
      filter_upwards [hAE hz.2,hvR,hcR] with r hr hv hc
      exact ⟨hr,hv,hc⟩
    have hAll' := ae_of_ae_map measurable_fst.aemeasurable hAll
    have hGz := hStop hz.2 (fun r=>T (z,r)) (he ▸ hTz)
    dsimp only at hGz
    rw [← hκz] at hGz
    let R₀ (y : DiskPair) := y.1.record a (T (z,y.1))
    let D₀ (y : DiskPair) := D (z,y)
    have hD₀ : D₀=ᵐ[κ z] recordCode ∘ R₀ := by
      filter_upwards [hAll'] with y hy
      change recordCode ((decodeRadial (encodeRadial y.1)).record a₀ (T (z,y.1)))=recordCode (y.1.record a (T (z,y.1)))
      rw [decodeRadial_encode hy.2.2.1,← radialCutRecord_eq p (u z).1 (u z).2]
      rfl
    have hR₀ : R₀=ᵐ[κ z] decodeRecordCode a ∘ D₀ := by
      filter_upwards [hD₀,hAll'] with y hy hc
      change D₀ y=recordCode (R₀ y) at hy
      change R₀ y=decodeRecordCode a (D₀ y)
      rw [hy]
      exact (decodeRecordCode_record hc.2.2.1 _).symm
    have hSigma : readSigma (κ z) D₀=readSigma (κ z) R₀ := by
      apply le_antisymm
      · rw [disk_readSigma_congr hD₀]
        exact readSigma_mono _ (observed_comp_le measurable_recordCode)
      · rw [disk_readSigma_congr hR₀]
        exact readSigma_mono _ (observed_comp_le (measurable_decodeRecordCode _))
    have hGd : GreenGiven (κ z) (readSigma (κ z) D₀) Prod.snd
        (fun y=>A (((u z),y.1),T (z,y.1))) (fun y=>y.1.residual (T (z,y.1))) := by
      rw [hSigma]
      exact hGz
    have hO : ∀ᵐ y∂κ z,IsOpen (y.1.residual (T (z,y.1))) ∧ y.1.residual (T (z,y.1))⊆IGBlueprint.D := by
      filter_upwards [hAll'] with y hy
      exact ⟨(radial_residual_open (radialValidityEvent_valid hy.2.2.1 hy.2.1) (hy.2.2.2.symm ▸ ENNReal.coe_lt_top)).1,sdiff_subset⟩
    have hGs := greenGiven_condDistrib_all (hDm.comp measurable_prodMk_left) measurable_snd.aemeasurable hO hGd
    filter_upwards [hAll',hGs,hSec z] with y hy hg hs
    refine ⟨hy,fun c=>?_⟩
    change (K₀ (z,D₀ y)).map _=_
    rw [hs]
    have hh := hg (comb dWin c)
    change (condDistrib (fun y : DiskPair=>y.2) (fun y=>D (z,y)) (κ z) (D (z,y))).map (fun g=>g (comb dWin c))=_ at hh
    rw [hh]
    congr 2
    have hc := hy.2.2.1
    change _=diskRecordCov _ _ (decodeRecordCode a₀ (D (z,y)))
    unfold D
    rw [decodeRadial_encode hc,decodeRecordCode_record hc]
    exact (diskRecordCov_eq a₀ hc hy.2.1 _ (hy.2.2.2.symm ▸ ENNReal.coe_lt_top) _ _).symm
  rw [← hlaw] at hGood
  refine ⟨K,inferInstance,hG',?_⟩
  filter_upwards [ae_of_ae_map hU hGood,hBack,hD,hT'] with x hx hb hd ht
  have hu := huQ x
  have hc := hx.1.2.2.1
  have hv := radialValidityEvent_valid hc hx.1.2.1
  refine ⟨hu ▸ hx.1.1,hv,hx.1.2.2.2,hc,?_⟩
  apply gaussian_disk_all_of_coords _ _ (radial_residual_open hv (hx.1.2.2.2.symm ▸ ENNReal.coe_lt_top)).1 sdiff_subset
  intro c
  change (K (H x)).map _=_
  rw [show K (H x)=K₀ (B (H x)) from Kernel.comap_apply _ _ _,hb]
  have he := hx.2 c
  change (K₀ (W (U x))).map _=gaussianReal (A (((u (F x),x.1.inward s),t (U x))) (comb dWin c)) _ at he
  rw [hu,ht,hd,radialCutRecord,decodeRecordCode_record hc,diskRecordCov_eq a₀ hc hx.1.2.1 _ (hx.1.2.2.2.symm ▸ ENNReal.coe_lt_top)] at he
  exact he

end IGBlueprint.Lib.N21_2
