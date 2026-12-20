import IGBlueprint.Lib.N21_2LaterRecordEval
import IGBlueprint.Lib.N21_2CutRestart

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 RMk
open InteractingSLE.Sec2.Assembly (PCode enc)

/-- A later plane past determines the earlier plane past and the
continuous normalized inward angle prefix between the two times. -/
theorem inward_prefix_of_plane_past {e f : PlaneRay} (he : e.generated) (hf : f.generated)
    (s : ℝ) (T : ℝ≥0) (h : e.past (s+T)=f.past (s+T)) :
    e.past s=f.past s ∧ (e.inward s).past T=(f.inward s).past T := by
  have hp (u : ℝ) (hu : u ≤ s+T) : cis (e.U u)=cis (f.U u) ∧ e.X u=f.X u ∧ e.η u=f.η u := by
    simpa [PlaneRay.past,min_eq_left hu] using congrFun h u
  have hs : s ≤ s+T := by linarith [T.2]
  have hP : e.past s=f.past s := by
    funext u
    exact Prod.ext (hp (min u s) ((min_le_right _ _).trans hs)).1
      (Prod.ext (hp _ ((min_le_right _ _).trans hs)).2.1 (hp _ ((min_le_right _ _).trans hs)).2.2)
  let U (x : ℝ) := ((e.U (min x (s+T))-e.U s:ℝ):ℂ)*Complex.I
  let V (x : ℝ) := ((f.U (min x (s+T))-f.U s:ℝ):ℂ)*Complex.I
  have hUc : Continuous U := (Complex.continuous_ofReal.comp (((N20_0.continuous_of_generated he).1.comp (continuous_id.min continuous_const)).sub continuous_const)).mul_const _
  have hVc : Continuous V := (Complex.continuous_ofReal.comp (((N20_0.continuous_of_generated hf).1.comp (continuous_id.min continuous_const)).sub continuous_const)).mul_const _
  have hExp : (fun x=>Complex.exp (U x))=(fun x=>Complex.exp (V x)) := by
    funext x
    change cis (e.U (min x (s+T))-e.U s)=cis (f.U (min x (s+T))-f.U s)
    simp only [sub_eq_add_neg,cis_add]
    rw [(hp _ (min_le_right _ _)).1]
    have hneg (u : ℝ) : cis (-u)=(cis u)⁻¹ := by unfold cis;rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg]
    rw [hneg,hneg,(hp _ hs).1]
  have hUV := Complex.isCoveringMap_exp.eq_of_comp_eq hUc hVc
    (funext fun x=>Subtype.ext (congrFun hExp x)) s (by simp [U,V,min_eq_left hs])
  have hdiff (u : ℝ) (hu : u ≤ s+T) : e.U u-e.U s=f.U u-f.U s := by
    have h' := congrArg Complex.im (congrFun hUV u)
    simpa [U,V,min_eq_left hu,Complex.mul_im] using h'
  have hw : e.w s=f.w s := by unfold PlaneRay.w fracTurn;rw [(hp _ hs).1]
  have hW (t : ℝ≥0) : (e.inward s).W (min T t)=(f.inward s).W (min T t) := by
    change e.w s-(e.U (s+(min T t:ℝ≥0))-e.U s)=f.w s-(f.U (s+(min T t:ℝ≥0))-f.U s)
    rw [hw,hdiff (s+(min T t:ℝ≥0)) (add_le_add_right (NNReal.coe_le_coe.2 (min_le_left T t)) s)]
  refine ⟨hP,Prod.ext (funext hW) (Prod.ext ?_ rfl)⟩
  funext i t
  change (e.inward s).V i (min T t)=(f.inward s).V i (min T t)
  by_cases hi : i=0
  · subst i
    change (e.inward s).W (min T t)-e.X (s+(min T t:ℝ≥0))=(f.inward s).W (min T t)-f.X (s+(min T t:ℝ≥0))
    rw [hW,(hp (s+(min T t:ℝ≥0)) (add_le_add_right (NNReal.coe_le_coe.2 (min_le_left T t)) s)).2.1]
  · simp [PlaneRay.inward,hi]

theorem exists_earlier_record_read (p : Seed) (hp : p.good) (s : ℝ) :
    ∃ f : CutRec→CutRec×Rec,Measurable f ∧
      ∀ᵐ e∂p.rayLaw,∀ T : ℝ≥0,f (e.record p.ρ (s+T))=(e.record p.ρ s,radialCutRecord p T (e.inward s)) := by
  obtain ⟨E,hE,hGood,hfull⟩ := exists_good_plane_codes p hp
  letI : StandardBorelSpace E := hE.standardBorel
  let hPL := rayLaw_planeLaw p hp
  letI := hPL.1
  obtain ⟨a,ha⟩ := hfull.exists
  letI : Nonempty E := ⟨⟨encodePlane a,ha⟩⟩
  let e (c : E) := decodePlane c.1
  have hem : Measurable e := measurable_decodePlane.comp measurable_subtype_coe
  have hec (c : E) : N20_0.planeCont (e c) := decodePlane_cont c.1
  have heg (c : E) : (e c).generated := (hGood c.1 c.2).1
  have hP : Measurable (fun c : E=>(e c).past s) :=
    measurable_snd.fst.comp (N20_0.measurable_record_of_cont hem hec measurable_const p.ρ)
  have hI := N20_0.measurable_inward_of_cont hem hec (s:=fun _=>s) measurable_const
  have hcR (c : E) : (e c).inward s∈RadTransfer.Cont := by
    have hc := hec c
    have hw : Continuous ((e c).inward s).W := continuous_const.sub ((hc.1.1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    refine ⟨hw,fun i=>?_⟩
    by_cases hi : i=0
    · subst i;exact hw.sub (hc.2.comp (continuous_const.add NNReal.continuous_coe))
    · simp only [PlaneRay.inward,if_neg hi];exact continuous_const
  let F (c : E×ℝ≥0) := (c.2,encodePlanePast ((e c.1).past (s+c.2)))
  let H (c : E×ℝ≥0) := (encodePlanePast ((e c.1).past s),(c.2,encodePast ((e c.1).inward s) c.2))
  have hEpast : Measurable (fun c : E×ℝ≥0=>encodePast ((e c.1).inward s) c.2) := by
    have h := measurable_encodePast_eval.comp ((hI.comp measurable_fst).prodMk measurable_snd)
    change Measurable (fun c : E×ℝ≥0=>encodePast (decodeRadial (encodeRadial ((e c.1).inward s))) c.2) at h
    simpa only [decodeRadial_encode (hcR _)] using h
  have hFm : Measurable F := measurable_snd.prodMk (measurable_encodePlanePast.comp (measurable_snd.fst.comp
    (N20_0.measurable_record_of_cont (hem.comp measurable_fst) (fun c=>hec c.1)
      (measurable_const.add (NNReal.continuous_coe.measurable.comp measurable_snd)) p.ρ)))
  have hHm : Measurable H := ((measurable_encodePlanePast.comp hP).comp measurable_fst).prodMk (measurable_snd.prodMk hEpast)
  let g := H ∘ Function.invFun F
  have hfac (c : E×ℝ≥0) : H c=g (F c) := by
    let d := Function.invFun F (F c)
    have hd : F d=F c := Function.invFun_eq ⟨c,rfl⟩
    have ht := congrArg Prod.fst hd
    change d.2=c.2 at ht
    have hp' := encodePlanePast_injectiveOn (continuous_planePast (hec d.1) (s+d.2)) (continuous_planePast (hec c.1) (s+c.2)) (congrArg Prod.snd hd)
    rw [ht] at hp'
    have hEq := inward_prefix_of_plane_past (heg d.1) (heg c.1) s c.2 hp'
    change H c=H d
    unfold H
    rw [ht,hEq.1]
    change (_,(_,encodePast ((e c.1).inward s) c.2))=(_,(_,encodePast ((e d.1).inward s) c.2))
    have hCode : encodePast ((e c.1).inward s) c.2=encodePast ((e d.1).inward s) c.2 := by
      unfold encodePast
      rw [hEq.2]
    rw [hCode]
  letI : StandardBorelSpace (ℕ→ℝ) := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace PCode := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace RealPathCode := StandardBorelSpace.prod
  letI : StandardBorelSpace PlanePastCode := StandardBorelSpace.prod
  letI : StandardBorelSpace RadialRecordCode := StandardBorelSpace.prod
  obtain ⟨f,hfm,hf⟩ := AeFactor.exists_factor hFm hHm (E:=univ) MeasurableSet.univ (ψ:=g) (fun c _=>hfac c)
  let V (z : CutRec) := f ((z.1-s).toNNReal,encodePlanePast z.2.1)
  have hVm : Measurable V := hfm.comp (((measurable_fst.sub_const s).real_toNNReal).prodMk (measurable_encodePlanePast.comp measurable_snd.fst))
  let P (z : CutRec) := decodePlanePast (V z).1
  have hPm : Measurable P := measurable_decodePlanePast.comp hVm.fst
  let J (z : CutRec) : CutRec := (s,P z,recordWordAt p s (s,P z,CircleWord.reciprocal 0 0 p.ρ))
  have hJm : Measurable J := measurable_const.prodMk (hPm.prodMk ((measurable_recordWordAt p s).comp (measurable_const.prodMk (hPm.prodMk measurable_const))))
  refine ⟨fun z=>(J z,decodeRecordCode (CircleWord.reciprocal 0 0 p.ρ) (V z).2),hJm.prodMk ((measurable_decodeRecordCode _).comp hVm.snd),?_⟩
  filter_upwards [hfull,hPL.2.1] with a ha hg T
  let c : E := ⟨encodePlane a,ha⟩
  have hdec : e c=a := decodePlane_encode ⟨N20_0.continuous_of_generated hg.1,hg.2.1⟩
  have hFc : F (c,T)=(T,encodePlanePast (a.past (s+T))) := by simp [F,hdec]
  have hV : V (a.record p.ρ (s+T))=H (c,T) := by
    unfold V
    change f (((s+(T:ℝ))-s).toNNReal,encodePlanePast (a.past (s+T)))=H (c,T)
    rw [show ((s+(T:ℝ))-s).toNNReal=T by simp,← hFc,← hf (c,T) (mem_univ _)]
  have hP' : P (a.record p.ρ (s+T))=a.past s := by
    unfold P
    rw [hV]
    change decodePlanePast (encodePlanePast ((e c).past s))=_
    rw [hdec,decodePlanePast_encode (continuous_planePast ⟨N20_0.continuous_of_generated hg.1,hg.2.1⟩ _)]
  refine Prod.ext ?_ ?_
  · unfold J
    rw [hP']
    change (_,_,recordWordAt p s (s,a.past s,CircleWord.reciprocal 0 0 p.ρ))=_
    rw [show recordWordAt p s (s,a.past s,CircleWord.reciprocal 0 0 p.ρ)=recordWordAt p s (a.record p.ρ s) from rfl,recordWordAt_eq]
    rfl
  · rw [hV]
    change decodeRecordCode _ (T,encodePast ((e c).inward s) T)=_
    rw [hdec]
    exact decodeRecordCode_record (hcR c |> (fun h=>hdec ▸ h)) T

end IGBlueprint.Lib.N21_2
