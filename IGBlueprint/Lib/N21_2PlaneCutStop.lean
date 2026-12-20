import IGBlueprint.Lib.N21_2StopFiber
import IGBlueprint.Lib.N21_2RationalKernel
import IGBlueprint.Lib.N21_2DiskRechartEval

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 RMk
open InteractingSLE.Sec2.Assembly (PCode enc)

/-- Restart the plane disk joint at the clipped value of any completed
plane record stop, retaining the full plane record. -/
theorem exists_plane_cut_stop (p : Seed) (hp : p.good) (s : ℝ)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    (hRat : ∀ a : CircleWord,a.ordered→¬a.killed→
      ∃ M : Radial×ℝ≥0→DiskField,Measurable M ∧
      (∀ᵐ r∂radial p.q (p.b/Real.sqrt p.q) a,r.sealedMeans a p.q p.b p.C (fun t=>M (r,t)) ∧
        ∀ φ : DiskTest,ContinuousOn (fun t=>M (r,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<r.life}) ∧
      ∀ τ : Radial→ℝ≥0,RationalRecordStop (radial p.q (p.b/Real.sqrt p.q) a) τ→
        let ν := (L a).restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        GreenGiven ν (readSigma ν (fun p : DiskPair=>p.1.record a (τ p.1))) Prod.snd (fun p=>M (p.1,τ p.1)) (fun p=>p.1.residual (τ p.1)) ∧
        Given ν (fun p : DiskPair=>p.1.record a (τ p.1)) (fun x=>(x.1.rest (τ x.1),x.1.rechart (a.strength p.q) (chi p.q) p.b (τ x.1) x.2)) (fun z=>L z.2.2))
    {Q : Measure (PlaneRay×DiskField)} [IsProbabilityMeasure Q]
    (hQ : Q.map Prod.fst=p.rayLaw)
    (hG : Given Q (fun x=>x.1.record p.ρ s) (fun x=>(x.1.inward s,x.2)) (fun z=>L z.2.2))
    {τ : PlaneRay→ℝ} (hτ : RecordStop p.rayLaw PlaneRay.past τ) :
    ∃ f : PlaneRay×DiskField→DiskField,Measurable f ∧
      (∀ᵐ x∂Q,let t := (τ x.1-s).toNNReal; f x=shift ((x.1.inward s).rechart p.a p.σ p.b t x.2) (normalHeight p ((x.1.inward s).W t))) ∧
      Given Q (fun x=>x.1.record p.ρ (s+(τ x.1-s).toNNReal)) (fun x=>(x.1.inward (s+(τ x.1-s).toNNReal),f x)) (fun z=>L z.2.2) := by
  let F (x : PlaneRay×DiskField) := x.1.record p.ρ s
  let G (x : PlaneRay×DiskField) := (x.1.inward s,x.2)
  let U (x : PlaneRay×DiskField) := (F x,G x)
  let μ := Q.map F
  have hU : AEMeasurable U Q := hG.1.prodMk hG.2.1
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hG.1).2 inferInstance
  obtain ⟨κ,hκ,hκL,hlaw⟩ := N1_1.map_pair_eq_compProd hG
  letI := hκ
  obtain ⟨K,hK,hKL⟩ := exists_diskKernel_markov p hL
  letI := hK
  obtain ⟨T,hTm,hT,hFib⟩ := exists_plane_stop_fiber p hp s hQ hτ hG.1 hG.2.1 hlaw
  obtain ⟨R,hRm,hR⟩ := exists_later_record_eval p hp s
  obtain ⟨B,hBm,hB⟩ := exists_disk_rechart_eval p
  let S (z : CutRec×Rec) : CutRec := R ((encodePlanePast z.1.2.1,(recordCode z.2).2),z.2.1)
  have hSm : Measurable S := hRm.comp (((measurable_encodePlanePast.comp measurable_fst.snd.fst).prodMk
    (measurable_snd.comp (measurable_recordCode.comp measurable_snd))).prodMk measurable_snd.fst)
  let t (z : CutRec×DiskPair) := T (z.1,z.2.1)
  have htm : Measurable t := hTm.comp (measurable_fst.prodMk measurable_snd.fst)
  let D (z : CutRec×DiskPair) := (decodeRadial (encodeRadial z.2.1)).record (CircleWord.reciprocal 0 0 p.ρ) (t z)
  have hDm : Measurable D := (measurable_record_eval _).comp ((measurable_encodeRadial.comp measurable_snd.fst).prodMk htm)
  let H (z : CutRec×DiskPair) : CutRec := S (z.1,D z)
  have hHm : Measurable H := hSm.comp (measurable_fst.prodMk hDm)
  let Z (z : Rec×DiskPair) : DiskPair := normalizePair p (z.1.2.2.w,z.2)
  have hZm : Measurable Z := (measurable_normalizePair p).comp ((measurable_cw.comp measurable_fst.snd.snd).prodMk measurable_snd)
  let J (z : CutRec×DiskPair) : DiskPair :=
    ((decodeRadial (encodeRadial z.2.1)).rest (t z),B ((enc z.2.1.W,t z),z.2.2))
  have hJm : Measurable J := (measurable_restRadial_eval.comp ((measurable_encodeRadial.comp measurable_snd.fst).prodMk htm)).prodMk
    (hBm.comp ((((OneStrong.measurable_enc.comp RadTransfer.measurable_obs.fst).comp measurable_snd.fst).prodMk htm).prodMk measurable_snd.snd))
  let V (z : CutRec×DiskPair) : DiskPair := Z (D z,J z)
  have hVm : Measurable V := hZm.comp (hDm.prodMk hJm)
  let tQ (x : PlaneRay×DiskField) := (τ x.1-s).toNNReal
  have hT' : ∀ᵐ x∂Q,t (U x)=tQ x := hT
  have hPL := rayLaw_planeLaw p hp
  have hAE : ∀ᵐ x∂Q,x.1.generated ∧ Continuous x.1.X ∧ x.1.normalized :=
    ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hPL.2.1)
  have hC : ∀ᵐ x∂Q,(x.1.inward s)∈RadTransfer.Cont := by
    filter_upwards [hAE] with x hx
    have hc := N20_0.continuous_of_generated hx.1
    have hw : Continuous (x.1.inward s).W := continuous_const.sub ((hc.1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    refine ⟨hw,fun i=>?_⟩
    by_cases hi : i=0
    · subst i;exact hw.sub (hx.2.1.comp (continuous_const.add NNReal.continuous_coe))
    · simp only [PlaneRay.inward,if_neg hi];exact continuous_const
  have hR' : ∀ᵐ x∂Q,H (U x)=x.1.record p.ρ (s+tQ x) := by
    have hh := ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hR)
    filter_upwards [hh,hC,hT'] with x hx hc ht
    change R ((encodePlanePast (x.1.past s), (recordCode (D (U x))).2), (D (U x)).1)=_
    change (t (U x))=tQ x at ht
    have hd : D (U x)=radialCutRecord p (tQ x) (x.1.inward s) := by
      unfold D radialCutRecord
      rw [ht,decodeRadial_encode hc]
    rw [hd]
    change R ((encodePlanePast (x.1.past s),encodePast (x.1.inward s) (tQ x)),tQ x)=_
    exact hx (tQ x)
  have hV' : ∀ᵐ x∂Q,V (U x)=(x.1.inward (s+tQ x),shift ((x.1.inward s).rechart p.a p.σ p.b (tQ x) x.2) (normalHeight p ((x.1.inward s).W (tQ x)))) := by
    filter_upwards [hC,hT'] with x hx ht
    have hword := normalized_cutWord p x.1 s (tQ x)
    have hd : D (U x)=radialCutRecord p (tQ x) (x.1.inward s) := by
      unfold D radialCutRecord
      rw [ht,decodeRadial_encode hx]
    change Z (D (U x),J (U x))=_
    rw [hd]
    change normalizePair p ((x.1.inward s).W (tQ x),((decodeRadial (encodeRadial (x.1.inward s))).rest (t (U x)),B ((enc (x.1.inward s).W,t (U x)),x.2)))=_
    rw [ht,decodeRadial_encode hx,hB _ hx.1]
    exact Prod.ext hword.2.2 rfl
  -- The two record identities needed to transport the conditional law.
  let a0 (z : CutRec) := recordWordAt p s z
  have ha0m : Measurable a0 := measurable_recordWordAt p s
  have hOld : ∀ᵐ z∂μ,z.2.2=a0 z ∧ (a0 z).ordered := by
    apply (ae_map_iff hG.1 ((measurableSet_word_eq measurable_snd.snd ha0m).inter (ha0m measurableSet_circleOrdered))).2
    filter_upwards [hAE] with x hx
    exact ⟨(recordWordAt_eq p x.1 s).symm,by change (recordWordAt p s (F x)).ordered;rw [show recordWordAt p s (F x)=x.1.initial p.ρ s from recordWordAt_eq p x.1 s];exact initial_ordered ((hx.1 s).2.2.2 s le_rfl).1 p.ρ⟩
  let w (z : CutRec×DiskPair) := (decodeRadial (encodeRadial z.2.1)).W (t z)
  let v (z : CutRec×DiskPair) := (decodeRadial (encodeRadial z.2.1)).V 0 (t z)
  have hwm : Measurable w := measurable_decodeRadial_W.comp ((measurable_encodeRadial.comp measurable_snd.fst).prodMk htm)
  have hvm : Measurable v := measurable_decodeRadial_V 0 |>.comp ((measurable_encodeRadial.comp measurable_snd.fst).prodMk htm)
  let good (z : CutRec×DiskPair) := w z-v z∈Icc 0 (2*π) ∧
    (H z).2.2=CircleWord.reciprocal (w z+normalTurn (w z)) (v z+normalTurn (w z)) p.ρ
  have hgood : MeasurableSet {z | good z} :=
    ((hwm.sub hvm) measurableSet_Icc).inter (measurableSet_word_eq (measurable_snd.snd.comp hHm)
      ((measurable_reciprocal p.ρ).comp ((hwm.add (measurable_normalTurn.comp hwm)).prodMk
        (hvm.add (measurable_normalTurn.comp hwm)))))
  have hgoodQ : ∀ᵐ x∂Q,good (U x) := by
    filter_upwards [hAE,hR',hC,hT'] with x hx hRx hc ht
    have hgap := ((hx.1 (s+tQ x)).2.2.2 (s+tQ x) le_rfl).1
    have hgap' : w (U x)-v (U x)=x.1.X (s+tQ x) := by
      change (decodeRadial (encodeRadial (x.1.inward s))).W (t (U x))-(decodeRadial (encodeRadial (x.1.inward s))).V 0 (t (U x))=_
      rw [ht,decodeRadial_encode hc]
      simp [PlaneRay.inward]
    refine ⟨hgap'.symm ▸ hgap,?_⟩
    rw [hRx]
    dsimp [w,v]
    rw [ht]
    change _=CircleWord.reciprocal ((decodeRadial (encodeRadial (x.1.inward s))).W (tQ x)+normalTurn ((decodeRadial (encodeRadial (x.1.inward s))).W (tQ x))) ((decodeRadial (encodeRadial (x.1.inward s))).V 0 (tQ x)+normalTurn ((decodeRadial (encodeRadial (x.1.inward s))).W (tQ x))) p.ρ
    rw [decodeRadial_encode hc]
    exact (normalized_cutWord p x.1 s (tQ x)).2.1.symm
  have hgμ : ∀ᵐ z∂μ ⊗ₘ κ,good z := by
    rw [← hlaw]
    exact (ae_map_iff hU hgood).2 hgoodQ
  have hgf : ∀ᵐ z∂μ,∀ᵐ y∂κ z,good (z,y) :=
    (Measure.ae_compProd_iff hgood).1 hgμ
  let K' : Kernel CutRec DiskPair := K.comap (fun z : CutRec=>z.2.2) measurable_snd.snd
  haveI : IsMarkovKernel K' := inferInstance
  have hcond (z : CutRec) (hz : z.2.2=a0 z ∧ (a0 z).ordered) (hκz : κ z=L z.2.2)
      (hg : ∀ᵐ y∂κ z,good (z,y)) (hτz : RationalRecordStop ((κ z).map Prod.fst) (fun r=>T (z,r))) :
      Given (κ z) (fun y=>H (z,y)) (fun y=>V (z,y)) K' := by
    -- The fixed-word restart is used only on its live probability-one event.
    let a := z.2.2
    let w0 := -((z.2.1 s).1.arg)
    let v0 := w0-(z.2.1 s).2.1
    have haeq : a=CircleWord.reciprocal w0 v0 p.ρ := hz.1
    have ha : a.ordered := by change z.2.2.ordered;rw [hz.1];exact hz.2
    have hwv : w0-v0∈Icc 0 (2*π) := by
      have hh := ha.2
      rw [haeq] at hh
      have h := hh ⟨0,by simp [CircleWord.reciprocal]⟩
      change v0+2*π*(1:ℤ)-w0∈Icc 0 (2*π) at h
      simp only [Int.cast_one,mul_one,mem_Icc] at h
      exact ⟨by linarith [h.2],by linarith [h.1]⟩
    have hP := disk_kernel_live p hp hL hwv
    have hc : ∀ᵐ r∂(κ z).map Prod.fst,r∈RadTransfer.Cont ∧ r.life=⊤ := by rw [hκz];change ∀ᵐ r∂(L a).map Prod.fst,r∈RadTransfer.Cont ∧ r.life=⊤;rw [haeq];exact hP.2.2.1
    have hkill : ¬a.killed := by
      rw [haeq,reciprocal_eq]
      exact N21_3.sw_not_killed (w:=w0) (v:=v0) (k:=1) p.ρ hp.2
    obtain ⟨M,hMm,hSeal,hStop⟩ := hRat a ha hkill
    have hνR : (κ z).map Prod.fst=radial p.q (p.b/Real.sqrt p.q) a := by
      rw [hκz]
      exact (hL.2 a ha).1.1
    have hτR : RationalRecordStop (radial p.q (p.b/Real.sqrt p.q) a) (fun r=>T (z,r)) := hνR ▸ hτz
    have hStop' := hStop (fun r=>T (z,r)) hτR
    have hLive : ∀ᵐ y∂L a,(T (z,y.1):ℝ≥0∞)<y.1.life := by
      have hh : ∀ᵐ r∂(L a).map Prod.fst,r∈RadTransfer.Cont ∧ r.life=⊤ := by rw [← hκz];exact hc
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hh] with y hy
      rw [hy.2];exact ENNReal.coe_lt_top
    have hν : (L a).restrict {y : DiskPair | (T (z,y.1):ℝ≥0∞)<y.1.life}=L a := Measure.restrict_eq_self_of_ae_mem hLive
    dsimp only at hStop'
    rw [hν] at hStop'
    have hG' : Given (κ z) (fun y=>D (z,y)) (J ∘ fun y=>(z,y)) (fun u=>L u.2.2) := by
      have hGiven := hStop'.2
      rw [← hκz] at hGiven
      apply RMk.given_congr hGiven
      · filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hc] with y hy
        change y.1.record a (T (z,y.1))=(decodeRadial (encodeRadial y.1)).record (CircleWord.reciprocal 0 0 p.ρ) (t (z,y))
        rw [decodeRadial_encode hy.1,haeq]
        exact (radialCutRecord_eq p w0 v0 (T (z,y.1)) y.1).symm
      · filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hc] with y hy
        have hstr : a.strength p.q=p.a := by rw [haeq,reciprocal_strength]
        change (y.1.rest (T (z,y.1)),y.1.rechart (a.strength p.q) (chi p.q) p.b (T (z,y.1)) y.2)=_
        change _=((decodeRadial (encodeRadial y.1)).rest (t (z,y)),B ((enc y.1.W,t (z,y)),y.2))
        rw [decodeRadial_encode hy.1,hB _ hy.1.1,hstr];rfl
    apply given_recode hG' (hR:=(hSm.comp measurable_prodMk_left)) hZm K'
    let raw (r : Rec) := CircleWord.reciprocal r.2.2.w (headV r.2.2) p.ρ
    let normalized (r : Rec) := CircleWord.reciprocal (r.2.2.w+normalTurn r.2.2.w)
      (headV r.2.2+normalTurn r.2.2.w) p.ρ
    have hwm : Measurable (fun r : Rec=>r.2.2.w) := measurable_cw.comp measurable_snd.snd
    have hvm : Measurable (fun r : Rec=>headV r.2.2) := measurable_headV.comp measurable_snd.snd
    have hrawm : Measurable raw := (measurable_reciprocal p.ρ).comp (hwm.prodMk hvm)
    have hnormm : Measurable normalized := (measurable_reciprocal p.ρ).comp
      ((hwm.add (measurable_normalTurn.comp hwm)).prodMk (hvm.add (measurable_normalTurn.comp hwm)))
    have hGoodRec : ∀ᵐ r∂(κ z).map (fun y=>D (z,y)),
        r.2.2.ordered ∧ (S (z,r)).2.2=normalized r ∧ r.2.2=raw r := by
      apply (ae_map_iff hG'.1 ((measurable_snd.snd measurableSet_circleOrdered).inter
        ((measurableSet_word_eq (measurable_snd.snd.comp (hSm.comp measurable_prodMk_left)) hnormm).inter
          (measurableSet_word_eq measurable_snd.snd hrawm)))).2
      filter_upwards [hg,ae_of_ae_map measurable_fst.aemeasurable hc] with y hy hcy
      have he : (D (z,y)).2.2=CircleWord.reciprocal ((decodeRadial (encodeRadial y.1)).W (t (z,y))) ((decodeRadial (encodeRadial y.1)).V 0 (t (z,y))) p.ρ := by
        simp only [D,Radial.record]
        rw [reciprocal_eq,atCut_sw,← reciprocal_eq]
      change (D (z,y)).2.2.ordered ∧ (S (z,D (z,y))).2.2=normalized (D (z,y)) ∧ (D (z,y)).2.2=raw (D (z,y))
      refine ⟨?_,?_ ,?_⟩
      · rw [he];exact reciprocal_ordered hy.1
      · change (H (z,y)).2.2=normalized (D (z,y))
        unfold normalized
        rw [he]
        exact hy.2
      · unfold raw
        rw [he]
        rfl
    filter_upwards [hGoodRec] with r hr
    have hraw : r.2.2=CircleWord.reciprocal r.2.2.w (headV r.2.2) p.ρ := hr.2.2
    have hw : r.2.2.w-headV r.2.2∈Icc 0 (2*π) := by
      have hh := hr.1.2
      rw [hraw] at hh
      have h := hh ⟨0,by simp [CircleWord.reciprocal]⟩
      change headV r.2.2+2*π*(1:ℤ)-r.2.2.w∈Icc 0 (2*π) at h
      simp only [Int.cast_one,mul_one,mem_Icc] at h
      exact ⟨by linarith [h.2],by linarith [h.1]⟩
    change (L r.2.2).map (fun y=>normalizePair p (r.2.2.w,y))=K ((S (z,r)).2.2)
    calc (L r.2.2).map (fun y=>normalizePair p (r.2.2.w,y))=
        (L (CircleWord.reciprocal r.2.2.w (headV r.2.2) p.ρ)).map (fun y=>normalizePair p (r.2.2.w,y)) := congrArg (fun a : CircleWord=>(L a).map (fun y=>normalizePair p (r.2.2.w,y))) hraw
      _ = L (normalized r) := normalize_kernel p hp hL hw
      _ = K ((S (z,r)).2.2) := by
        rw [hr.2.1,hKL _]
        apply reciprocal_ordered
        rw [show r.2.2.w+normalTurn r.2.2.w-(headV r.2.2+normalTurn r.2.2.w)=r.2.2.w-headV r.2.2 by ring]
        exact hw
  have hMix : Given (μ ⊗ₘ κ) H V K' := given_compProd_mix hHm hVm K' (by
    filter_upwards [hOld,hκL,hgf,hFib] with z hz hk hg ht
    exact hcond z hz hk hg ht)
  have hGiven : Given Q (H ∘ U) (V ∘ U) K' := by
    apply given_pullback hU K'
    rwa [hlaw]
  have hfm : AEMeasurable (fun x=>(V (U x)).2) Q := measurable_snd.comp_aemeasurable hGiven.2.1
  let f := hfm.mk _
  have heF : (fun x=>(V (U x)).2)=ᵐ[Q] f := hfm.ae_eq_mk
  have hf : Measurable f := hfm.measurable_mk
  have hg' : Given Q (fun x=>x.1.record p.ρ (s+tQ x)) (fun x=>(x.1.inward (s+tQ x),f x)) K' :=
    RMk.given_congr hGiven hR' (by
      filter_upwards [hV',heF] with x hx hy
      have hh : (V (U x)).1=x.1.inward (s+tQ x) := congrArg Prod.fst hx
      exact Prod.ext hh hy)
  have hOrd' : ∀ᵐ z∂Q.map (fun x=>x.1.record p.ρ (s+tQ x)),z.2.2.ordered := by
    apply (ae_map_iff hg'.1 (measurable_snd.snd measurableSet_circleOrdered)).2
    exact hAE.mono fun x hx=>initial_ordered ((hx.1 (s+tQ x)).2.2.2 (s+tQ x) le_rfl).1 p.ρ
  exact ⟨f,hf,by filter_upwards [hV',heF] with x hx hy;exact hy.symm.trans (congrArg Prod.snd hx),
    N20_0.given_kernel_congr hg' (hOrd'.mono fun z hz=>hKL z.2.2 hz)⟩

end IGBlueprint.Lib.N21_2
