import IGBlueprint.Lib.N21_2LaterRecord
import IGBlueprint.Lib.N21_2GoodCode

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair
open InteractingSLE.Sec2.Assembly (PCode enc)

theorem measurable_encodePast_eval : Measurable (fun x : Radial×ℝ≥0=>encodePast (decodeRadial (encodeRadial x.1)) x.2) := by
  have h (x : Radial×ℝ≥0) : encodePast (decodeRadial (encodeRadial x.1)) x.2=stopRadialCode x.2 (encodeRadial x.1) := rfl
  simp_rw [h]
  exact measurable_stopRadialCode_eval.comp ((measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd)

/-- The later plane record is Borel in the initial past, the stopped
radial past and the elapsed time, simultaneously for all elapsed times. -/
theorem exists_later_record_eval (p : Seed) (hp : p.good) (s : ℝ) :
    ∃ f : (PlanePastCode × RadialCode) × ℝ≥0→ℝ × PlanePast × CircleWord,Measurable f ∧
      ∀ᵐ e∂p.rayLaw,∀ T : ℝ≥0,f ((encodePlanePast (e.past s),encodePast (e.inward s) T),T)=e.record p.ρ (s+T) := by
  obtain ⟨E,hE,hGood,hfull⟩ := exists_good_plane_codes p hp
  letI : StandardBorelSpace E := hE.standardBorel
  have hPL := N21_3.rayLaw_planeLaw p hp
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
  let F (c : E×ℝ≥0) := ((encodePlanePast ((e c.1).past s),encodePast ((e c.1).inward s) c.2),c.2)
  let H (c : E×ℝ≥0) := encodePlanePast ((e c.1).past (s+c.2))
  have hEpast : Measurable (fun c : E×ℝ≥0=>encodePast ((e c.1).inward s) c.2) := by
    have h := measurable_encodePast_eval.comp ((hI.comp measurable_fst).prodMk measurable_snd)
    change Measurable (fun c : E×ℝ≥0=>encodePast (decodeRadial (encodeRadial ((e c.1).inward s))) c.2) at h
    simpa only [decodeRadial_encode (hcR _)] using h
  have hFm : Measurable F := (((measurable_encodePlanePast.comp hP).comp measurable_fst).prodMk hEpast).prodMk measurable_snd
  have hHm : Measurable H := measurable_encodePlanePast.comp (measurable_snd.fst.comp
    (N20_0.measurable_record_of_cont (hem.comp measurable_fst) (fun c=>hec c.1)
      (measurable_const.add (NNReal.continuous_coe.measurable.comp measurable_snd)) p.ρ))
  let g (x : (PlanePastCode×RadialCode)×ℝ≥0) := H (Function.invFun F x)
  have hfac (c : E×ℝ≥0) : H c=g (F c) := by
    let d := Function.invFun F (F c)
    have hd : F d=F c := Function.invFun_eq ⟨c,rfl⟩
    have ht : d.2=c.2 := congrArg (fun x : (PlanePastCode×RadialCode)×ℝ≥0=>x.2) hd
    have hp' := encodePlanePast_injectiveOn (continuous_planePast (hec d.1) s) (continuous_planePast (hec c.1) s) (congrArg (Prod.fst ∘ Prod.fst) hd)
    have hr : ((e d.1).inward s).past c.2=((e c.1).inward s).past c.2 := by
      have h := congrArg (decodePast ∘ Prod.snd ∘ Prod.fst) hd
      simpa only [F,Function.comp_apply,ht,decodePast_encodePast (hcR d.1),decodePast_encodePast (hcR c.1)] using h
    change H c=H d
    dsimp [H]
    rw [ht]
    exact congrArg encodePlanePast (plane_past_eq_of_inward_prefix (heg d.1) (heg c.1) s c.2 hp' hr).symm
  letI : StandardBorelSpace (ℕ→ℝ) := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace PCode := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace RealPathCode := StandardBorelSpace.prod
  letI : StandardBorelSpace PlanePastCode := StandardBorelSpace.prod
  letI : StandardBorelSpace (PlanePastCode × RadialCode) := StandardBorelSpace.prod
  obtain ⟨f,hfm,hf⟩ := AeFactor.exists_factor hFm hHm (E:=univ) MeasurableSet.univ (ψ:=g) (fun c _=>hfac c)
  let A := (PlanePastCode×RadialCode)×ℝ≥0
  let R (x : A) := decodePlanePast (f x)
  let time (x : A) : ℝ := s+x.2
  let W (x : A) := -((R x (time x)).1.arg)
  let J (x : A) := CircleWord.reciprocal (W x) (W x-(R x (time x)).2.1) p.ρ
  have hRm : Measurable R := measurable_decodePlanePast.comp hfm
  have htm : Measurable time := measurable_const.add (NNReal.continuous_coe.measurable.comp measurable_snd)
  have hEval : Measurable (fun x : A=>R x (time x)) := by
    apply measurable_uncurry_of_continuous_of_measurable (u:=fun t x=>R x t) (fun x=>?_) (fun t=>(measurable_pi_apply t).comp hRm) |>.comp (htm.prodMk measurable_id)
    exact ((Complex.continuous_ofReal.comp (continuous_decodeRealPath _)).add ((Complex.continuous_ofReal.comp (continuous_decodeRealPath _)).mul_const Complex.I)).prodMk
      ((continuous_decodeRealPath _).prodMk ((Complex.continuous_ofReal.comp (continuous_decodeRealPath _)).add ((Complex.continuous_ofReal.comp (continuous_decodeRealPath _)).mul_const Complex.I)))
  have hWm : Measurable W := (Complex.measurable_arg.comp hEval.fst).neg
  have hJm : Measurable J := (N21_3.measurable_reciprocal p.ρ).comp (hWm.prodMk (hWm.sub hEval.snd.fst))
  refine ⟨fun x=>(time x,R x,J x),htm.prodMk (hRm.prodMk hJm),?_⟩
  filter_upwards [hfull,hPL.2.1] with a ha hg
  intro T
  let c : E := ⟨encodePlane a,ha⟩
  have hdec : e c=a := decodePlane_encode ⟨N20_0.continuous_of_generated hg.1,hg.2.1⟩
  have hFc : F (c,T)=((encodePlanePast (a.past s),encodePast (a.inward s) T),T) :=
    congrArg (fun b : PlaneRay=>((encodePlanePast (b.past s),encodePast (b.inward s) T),T)) hdec
  have hR' : R (F (c,T))=a.past (s+T) := by
    dsimp [R]
    rw [← hf (c,T) (mem_univ _)]
    change decodePlanePast (encodePlanePast ((e c).past (s+T)))=_
    rw [hdec,decodePlanePast_encode (continuous_planePast ⟨N20_0.continuous_of_generated hg.1,hg.2.1⟩ _)]
  rw [← hFc]
  change (s+T,R (F (c,T)),J (F (c,T)))=_
  simp [J,W,hR',time,F,PlaneRay.record,PlaneRay.initial,PlaneRay.w,PlaneRay.v,PlaneRay.past,fracTurn]

end IGBlueprint.Lib.N21_2
