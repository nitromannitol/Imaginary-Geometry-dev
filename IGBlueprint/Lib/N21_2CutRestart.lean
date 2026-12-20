import IGBlueprint.Lib.N21_2LaterRecord
import IGBlueprint.Lib.N21_2NormalizeRestart
import IGBlueprint.Lib.N21_2DiskRechartRead
import IGBlueprint.Lib.N21_2GivenRecode
import IGBlueprint.Lib.N21_2GivenPull
import IGBlueprint.Lib.N21_2GivenMix
import IGBlueprint.Lib.N21_2CutUnique
import IGBlueprint.Lib.N21_2WordEq
import IGBlueprint.Lib.N21_2PlaneCut

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 RMk
open InteractingSLE.Sec2.Assembly (PCode enc)
abbrev CutRec := ℝ × PlanePast × CircleWord

theorem exists_diskKernel_markov (p : Seed) {L : CircleWord→Measure DiskPair}
    (hL : DiskKernels p.q p.b p.C L) : ∃ κ : Kernel CircleWord DiskPair,IsMarkovKernel κ ∧
    ∀ a,a.ordered→κ a=L a := by
  obtain ⟨F,hFm,hF⟩ := hL.1.1
  let G (a : CircleWord) := if a.ordered then F a else Measure.dirac ((default:Radial),(0:DiskField))
  have hG : Measurable G := Measurable.ite measurableSet_circleOrdered hFm measurable_const
  have hGP (a : CircleWord) : IsProbabilityMeasure (G a) := by
    by_cases ha : a.ordered
    · simpa only [G,if_pos ha,hF ha] using hL.1.2 a ha
    · simp only [G,if_neg ha];infer_instance
  exact ⟨⟨G,hG⟩,⟨hGP⟩,fun a ha=>by change G a=L a; simp only [G,if_pos ha,hF ha]⟩

-- At fixed physical time, use a fixed-coordinate read even on
-- arbitrary record tuples.
def recordWordAt (p : Seed) (s : ℝ) (z : CutRec) : CircleWord :=
  CircleWord.reciprocal (-((z.2.1 s).1.arg)) (-((z.2.1 s).1.arg)-(z.2.1 s).2.1) p.ρ

theorem measurable_recordWordAt (p : Seed) (s : ℝ) : Measurable (recordWordAt p s) := by
  have h : Measurable (fun z : CutRec=>z.2.1 s) := (measurable_pi_apply s).comp measurable_snd.fst
  have hw : Measurable (fun z : CutRec=>-((z.2.1 s).1.arg)) := (Complex.measurable_arg.comp h.fst).neg
  exact (measurable_reciprocal p.ρ).comp (hw.prodMk (hw.sub h.snd.fst))

theorem recordWordAt_eq (p : Seed) (e : PlaneRay) (s : ℝ) :
    recordWordAt p s (e.record p.ρ s)=e.initial p.ρ s := by
  simp [recordWordAt,PlaneRay.record,PlaneRay.initial,PlaneRay.w,PlaneRay.v,PlaneRay.past,fracTurn]

def radialCutRecord (p : Seed) (T : ℝ≥0) (r : Radial) :=
  r.record (CircleWord.reciprocal 0 0 p.ρ) T

theorem radialCutRecord_eq (p : Seed) (w v : ℝ) (T : ℝ≥0) (r : Radial) :
    radialCutRecord p T r=r.record (CircleWord.reciprocal w v p.ρ) T := by
  unfold radialCutRecord Radial.record
  rw [reciprocal_eq,atCut_sw,reciprocal_eq,atCut_sw]

theorem normalized_cutWord (p : Seed) (e : PlaneRay) (s : ℝ) (T : ℝ≥0) :
    let w := (e.inward s).W T
    let v := (e.inward s).V 0 T
    normalTurn w=e.w (s+T)-w ∧
      CircleWord.reciprocal (w+normalTurn w) (v+normalTurn w) p.ρ=e.initial p.ρ (s+T) ∧
      turnRadial (normalTurn w) ((e.inward s).rest T)=e.inward (s+T) := by
  intro w v
  obtain ⟨k,hrest,hword⟩ := inward_rest_turn e p.ρ s T
  have hW := congrArg CircleWord.w hword
  change e.w (s+T)=w+2*π*k at hW
  have hc : cis (-w)=cis (-e.w (s+T)) := by
    rw [hW,show -(w+2*π*k)=-w+2*π*(-k:ℤ) by push_cast;ring,cis_add,cis_int,mul_one]
  have hturn : normalTurn w=e.w (s+T)-w := by
    unfold normalTurn fracTurn
    rw [hc]
    congr 1
    unfold PlaneRay.w
    simp only [neg_neg]
    rw [cis_fracTurn']
    rfl
  have heq : normalTurn w=2*π*k := by rw [hturn,hW];ring
  exact ⟨hturn,by rw [heq];exact hword.symm,by rw [heq];exact hrest.symm⟩

/-- Restarting the actual complete plane-and-disk joint at a later
deterministic cut again gives the same prescribed disk kernel, with
the canonical bounded angle normalization. -/
theorem exists_plane_cut_restart (p : Seed) (hp : p.good) (s : ℝ) (T : ℝ≥0)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    {Q : Measure (PlaneRay×DiskField)} [IsProbabilityMeasure Q]
    (hQ : Q.map Prod.fst=p.rayLaw)
    (hG : Given Q (fun x=>x.1.record p.ρ s) (fun x=>(x.1.inward s,x.2)) (fun z=>L z.2.2)) :
    ∃ f : PlaneRay×DiskField→DiskField,Measurable f ∧
      (∀ᵐ x∂Q,f x=shift ((x.1.inward s).rechart p.a p.σ p.b T x.2) (normalHeight p ((x.1.inward s).W T))) ∧
      let Q' := Q.map (fun x=>(x.1,f x))
      Q'.map Prod.fst=p.rayLaw ∧
      Given Q' (fun x=>x.1.record p.ρ (s+T)) (fun x=>(x.1.inward (s+T),x.2)) (fun z=>L z.2.2) := by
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
  obtain ⟨R,hRm,hR⟩ := exists_later_record_read p hp s T
  obtain ⟨B,hBm,hB⟩ := exists_disk_rechart_read p T
  let S (z : CutRec×Rec) : CutRec := R (encodePlanePast z.1.2.1,(recordCode z.2).2)
  have hSm : Measurable S := hRm.comp ((measurable_encodePlanePast.comp measurable_fst.snd.fst).prodMk
    (measurable_snd.comp (measurable_recordCode.comp measurable_snd)))
  let H (z : CutRec×DiskPair) : CutRec := S (z.1,radialCutRecord p T z.2.1)
  have hHm : Measurable H := hSm.comp (measurable_fst.prodMk ((measurable_radial_record_reciprocal 0 0 p.ρ T).comp measurable_snd.fst))
  let Z (z : Rec×DiskPair) : DiskPair := normalizePair p (z.1.2.2.w,z.2)
  have hZm : Measurable Z := (measurable_normalizePair p).comp ((measurable_cw.comp measurable_fst.snd.snd).prodMk measurable_snd)
  let J (z : CutRec×DiskPair) : DiskPair :=
    ((decodeRadial (encodeRadial z.2.1)).rest T,B (enc z.2.1.W,z.2.2))
  have hJm : Measurable J := (measurable_restRadial_eval.comp ((measurable_encodeRadial.comp measurable_snd.fst).prodMk measurable_const)).prodMk
    (hBm.comp (((OneStrong.measurable_enc.comp RadTransfer.measurable_obs.fst).comp measurable_snd.fst).prodMk measurable_snd.snd))
  let V (z : CutRec×DiskPair) := Z (radialCutRecord p T z.2.1,J z)
  have hVm : Measurable V := hZm.comp (((measurable_radial_record_reciprocal 0 0 p.ρ T).comp measurable_snd.fst).prodMk hJm)
  have hPL := rayLaw_planeLaw p hp
  have hAE : ∀ᵐ x∂Q,x.1.generated ∧ Continuous x.1.X ∧ x.1.normalized :=
    ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hPL.2.1)
  have hR' : ∀ᵐ x∂Q,H (U x)=x.1.record p.ρ (s+T) := by
    have hh := ae_of_ae_map measurable_fst.aemeasurable (hQ.symm ▸ hR)
    filter_upwards [hh] with x hx
    change R (encodePlanePast (x.1.past s),encodePast (x.1.inward s) T)=_
    exact hx
  have hC : ∀ᵐ x∂Q,(x.1.inward s)∈RadTransfer.Cont := by
    filter_upwards [hAE] with x hx
    have hc := N20_0.continuous_of_generated hx.1
    have hw : Continuous (x.1.inward s).W := continuous_const.sub ((hc.1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    refine ⟨hw,fun i=>?_⟩
    by_cases hi : i=0
    · subst i;exact hw.sub (hx.2.1.comp (continuous_const.add NNReal.continuous_coe))
    · simp only [PlaneRay.inward,if_neg hi];exact continuous_const
  have hV' : ∀ᵐ x∂Q,V (U x)=(x.1.inward (s+T),shift ((x.1.inward s).rechart p.a p.σ p.b T x.2) (normalHeight p ((x.1.inward s).W T))) := by
    filter_upwards [hC] with x hx
    have ht := normalized_cutWord p x.1 s T
    change normalizePair p ((x.1.inward s).W T,((decodeRadial (encodeRadial (x.1.inward s))).rest T,B (enc (x.1.inward s).W,x.2)))=_
    rw [decodeRadial_encode hx,hB _ hx.1]
    exact Prod.ext ht.2.2 rfl
  -- The two record identities needed to transport the conditional law.
  let a0 (z : CutRec) := recordWordAt p s z
  have ha0m : Measurable a0 := measurable_recordWordAt p s
  have hOld : ∀ᵐ z∂μ,z.2.2=a0 z ∧ (a0 z).ordered := by
    apply (ae_map_iff hG.1 ((measurableSet_word_eq measurable_snd.snd ha0m).inter (ha0m measurableSet_circleOrdered))).2
    filter_upwards [hAE] with x hx
    exact ⟨(recordWordAt_eq p x.1 s).symm,by change (recordWordAt p s (F x)).ordered;rw [show recordWordAt p s (F x)=x.1.initial p.ρ s from recordWordAt_eq p x.1 s];exact initial_ordered ((hx.1 s).2.2.2 s le_rfl).1 p.ρ⟩
  let w (z : CutRec×DiskPair) := z.2.1.W T
  let v (z : CutRec×DiskPair) := z.2.1.V 0 T
  have hwm : Measurable w := (RadTransfer.measurable_W T).comp measurable_snd.fst
  have hvm : Measurable v := (RadTransfer.measurable_V 0 T).comp measurable_snd.fst
  let good (z : CutRec×DiskPair) := w z-v z∈Icc 0 (2*π) ∧
    (H z).2.2=CircleWord.reciprocal (w z+normalTurn (w z)) (v z+normalTurn (w z)) p.ρ
  have hgood : MeasurableSet {z | good z} :=
    ((hwm.sub hvm) measurableSet_Icc).inter (measurableSet_word_eq (measurable_snd.snd.comp hHm)
      ((measurable_reciprocal p.ρ).comp ((hwm.add (measurable_normalTurn.comp hwm)).prodMk
        (hvm.add (measurable_normalTurn.comp hwm)))))
  have hgoodQ : ∀ᵐ x∂Q,good (U x) := by
    filter_upwards [hAE,hR'] with x hx hRx
    have hgap := ((hx.1 (s+T)).2.2.2 (s+T) le_rfl).1
    have hgap' : w (U x)-v (U x)=x.1.X (s+T) := by simp [w,v,U,G,PlaneRay.inward]
    refine ⟨hgap'.symm ▸ hgap,?_⟩
    rw [hRx]
    exact (normalized_cutWord p x.1 s T).2.1.symm
  have hgμ : ∀ᵐ z∂μ ⊗ₘ κ,good z := by
    rw [← hlaw]
    exact (ae_map_iff hU hgood).2 hgoodQ
  have hgf : ∀ᵐ z∂μ,∀ᵐ y∂κ z,good (z,y) :=
    (Measure.ae_compProd_iff hgood).1 hgμ
  let K' : Kernel CutRec DiskPair := K.comap (fun z : CutRec=>z.2.2) measurable_snd.snd
  haveI : IsMarkovKernel K' := inferInstance
  have hcond (z : CutRec) (hz : z.2.2=a0 z ∧ (a0 z).ordered) (hκz : κ z=L z.2.2)
      (hg : ∀ᵐ y∂κ z,good (z,y)) :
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
    obtain ⟨M,_,hStop⟩ := (hL.2 a ha).2.2
    have hStop' := hStop (fun _=>T) (radialRecordStop_const _ T)
    have hLive : ∀ᵐ y∂L a,(T:ℝ≥0∞)<y.1.life := by
      have hh : ∀ᵐ r∂(L a).map Prod.fst,r∈RadTransfer.Cont ∧ r.life=⊤ := by rw [← hκz];exact hc
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hh] with y hy
      rw [hy.2];exact ENNReal.coe_lt_top
    have hν : (L a).restrict {y : DiskPair | (T:ℝ≥0∞)<y.1.life}=L a := Measure.restrict_eq_self_of_ae_mem hLive
    dsimp only at hStop'
    rw [hν] at hStop'
    have hG' : Given (κ z) (fun y=>radialCutRecord p T y.1) (J ∘ fun y=>(z,y)) (fun u=>L u.2.2) := by
      have hGiven := hStop'.2.2
      rw [← hκz] at hGiven
      apply RMk.given_congr hGiven
      · exact ae_of_all _ fun y=>by rw [haeq];exact (radialCutRecord_eq p w0 v0 T y.1).symm
      · filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hc] with y hy
        change (y.1.rest T,y.1.rechart (a.strength p.q) (chi p.q) p.b T y.2)=J (z,y)
        have hstr : a.strength p.q=p.a := by rw [haeq,reciprocal_strength]
        change _=((decodeRadial (encodeRadial y.1)).rest T,B (enc y.1.W,y.2))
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
    have hGoodRec : ∀ᵐ r∂(κ z).map (fun y=>radialCutRecord p T y.1),
        r.2.2.ordered ∧ (S (z,r)).2.2=normalized r ∧ r.2.2=raw r := by
      apply (ae_map_iff hG'.1 ((measurable_snd.snd measurableSet_circleOrdered).inter
        ((measurableSet_word_eq (measurable_snd.snd.comp (hSm.comp measurable_prodMk_left)) hnormm).inter
          (measurableSet_word_eq measurable_snd.snd hrawm)))).2
      filter_upwards [hg] with y hy
      have he : (radialCutRecord p T y.1).2.2=CircleWord.reciprocal (y.1.W T) (y.1.V 0 T) p.ρ := by
        simp only [radialCutRecord,Radial.record]
        rw [reciprocal_eq,atCut_sw,← reciprocal_eq]
      change (radialCutRecord p T y.1).2.2.ordered ∧ (S (z,radialCutRecord p T y.1)).2.2=normalized (radialCutRecord p T y.1) ∧ (radialCutRecord p T y.1).2.2=raw (radialCutRecord p T y.1)
      refine ⟨?_,?_ ,?_⟩
      · rw [he];exact reciprocal_ordered hy.1
      · change (H (z,y)).2.2=normalized (radialCutRecord p T y.1)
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
    filter_upwards [hOld,hκL,hgf] with z hz hk hg
    exact hcond z hz hk hg)
  have hGiven : Given Q (H ∘ U) (V ∘ U) K' := by
    apply given_pullback hU K'
    rwa [hlaw]
  have hfm : AEMeasurable (fun x=>(V (U x)).2) Q := measurable_snd.comp_aemeasurable hGiven.2.1
  let f := hfm.mk _
  have heF : (fun x=>(V (U x)).2)=ᵐ[Q] f := hfm.ae_eq_mk
  have hf : Measurable f := hfm.measurable_mk
  let E (x : PlaneRay×DiskField) := (x.1,f x)
  have hE : Measurable E := measurable_fst.prodMk hf
  let Q' := Q.map E
  have hQ'f : Q'.map Prod.fst=p.rayLaw := by rw [Measure.map_map measurable_fst hE];exact hQ
  have hF' : AEMeasurable (fun x : PlaneRay×DiskField=>x.1.record p.ρ (s+T)) Q' :=
    (hQ'f.symm ▸ (hPL.2.2 (s+T)).2.2.1).comp_measurable measurable_fst
  have hG' : AEMeasurable (fun x : PlaneRay×DiskField=>(x.1.inward (s+T),x.2)) Q' :=
    ((hQ'f.symm ▸ (hPL.2.2 (s+T)).2.2.2.1).comp_measurable measurable_fst).prodMk measurable_snd.aemeasurable
  have hGiven' : Given Q' (fun x=>x.1.record p.ρ (s+T)) (fun x=>(x.1.inward (s+T),x.2)) K' :=
    given_map_of_comp_ae hE hF' hG' (RMk.given_congr hGiven hR' (by
      filter_upwards [hV',heF] with x hx hy
      have hh : (V (U x)).1=x.1.inward (s+T) := congrArg Prod.fst hx
      exact Prod.ext hh hy))
  have hOrd' : ∀ᵐ z∂Q'.map (fun x=>x.1.record p.ρ (s+T)),z.2.2.ordered := by
    apply (ae_map_iff hF' (measurable_snd.snd measurableSet_circleOrdered)).2
    have he := ae_of_ae_map measurable_fst.aemeasurable (hQ'f.symm ▸ hPL.2.1)
    exact he.mono fun x hx=>initial_ordered ((hx.1 (s+T)).2.2.2 (s+T) le_rfl).1 p.ρ
  exact ⟨f,hf,by filter_upwards [hV',heF] with x hx hy;exact hy.symm.trans (congrArg Prod.snd hx),
    hQ'f,N20_0.given_kernel_congr hGiven' (hOrd'.mono fun z hz=>hKL z.2.2 hz)⟩

end IGBlueprint.Lib.N21_2
