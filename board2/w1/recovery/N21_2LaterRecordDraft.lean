import IGBlueprint.Lib.N21_2LaterPast
import IGBlueprint.Lib.N21_2ReciprocalRead
import IGBlueprint.Lib.N21_1PairCodePast

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair
open InteractingSLE.Sec2.Assembly (PCode enc)

def decodePlanePast (c : PlanePastCode) (u : ℝ) : ℂ × ℝ × ℂ :=
  ((decodeRealPath c.1 u:ℂ)+(decodeRealPath c.2.1 u:ℂ)*Complex.I,decodeRealPath c.2.2.1 u,
    (decodeRealPath c.2.2.2.1 u:ℂ)+(decodeRealPath c.2.2.2.2 u:ℂ)*Complex.I)

theorem measurable_decodePlanePast : Measurable decodePlanePast := by
  apply Measurable.of_eval
  intro u
  have h (f : PlanePastCode→RealPathCode) (hf : Measurable f) : Measurable (fun c=>decodeRealPath (f c) u) :=
    (measurable_pi_apply u).comp (measurable_decodeRealPath.comp hf)
  exact ((Complex.measurable_ofReal.comp (h _ measurable_fst)).add
    ((Complex.measurable_ofReal.comp (h _ measurable_snd.fst)).mul_const Complex.I)).prodMk
      ((h _ measurable_snd.snd.fst).prodMk ((Complex.measurable_ofReal.comp (h _ measurable_snd.snd.snd.fst)).add
        ((Complex.measurable_ofReal.comp (h _ measurable_snd.snd.snd.snd)).mul_const Complex.I)))

theorem decodePlanePast_encode {f : PlanePast} (hf : Continuous f) : decodePlanePast (encodePlanePast f)=f := by
  funext u
  have h1 : Continuous (fun u : ℝ=>(f u).1.re) := Complex.continuous_re.comp hf.fst
  have h2 : Continuous (fun u : ℝ=>(f u).1.im) := Complex.continuous_im.comp hf.fst
  have h3 := hf.snd.fst
  have h4 : Continuous (fun u : ℝ=>(f u).2.2.re) := Complex.continuous_re.comp hf.snd.snd
  have h5 : Continuous (fun u : ℝ=>(f u).2.2.im) := Complex.continuous_im.comp hf.snd.snd
  simp only [decodePlanePast,encodePlanePast,decodeRealPath_encode h1,decodeRealPath_encode h2,decodeRealPath_encode h3,
    decodeRealPath_encode h4,decodeRealPath_encode h5]
  simp only [Complex.re_add_im,Prod.eta]

theorem measurable_encodePast (T : ℝ≥0) : Measurable (fun r : Radial=>encodePast r T) := by
  have h := measurable_radial_past T
  exact (OneStrong.measurable_enc.comp h.fst).prodMk
    ((Measurable.of_eval fun i=>OneStrong.measurable_enc.comp ((measurable_pi_apply i).comp h.snd.fst)).prodMk h.snd.snd)

theorem decodePast_encodePast {r : Radial} (hc : r∈RadTransfer.Cont) (T : ℝ≥0) :
    decodePast (encodePast r T)=r.past T := by
  unfold encodePast decodePast decodeRadial
  have hW : Continuous (r.past T).1 := hc.1.comp (continuous_const.min continuous_id)
  have hV (i : ℕ) : Continuous ((r.past T).2.1 i) := (hc.2 i).comp (continuous_const.min continuous_id)
  simp only [decodeAngle_enc hW,decodeAngle_enc (hV _),Prod.mk.eta]

/-- Borel recovery of the later physical record from the earlier
physical past and the intervening radial record. -/
theorem exists_later_record_read (p : Seed) (hp : p.good) (s : ℝ) (T : ℝ≥0) :
    ∃ f : PlanePastCode × RadialCode→ℝ × PlanePast × CircleWord,Measurable f ∧
      ∀ᵐ e∂p.rayLaw,f (encodePlanePast (e.past s),encodePast (e.inward s) T)=e.record p.ρ (s+T) := by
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
  have hP (u : ℝ) : Measurable (fun c : E=>(e c).past u) :=
    measurable_snd.fst.comp (N20_0.measurable_record_of_cont hem hec measurable_const p.ρ)
  have hI := N20_0.measurable_inward_of_cont hem hec (s:=fun _=>s) measurable_const
  let F (c : E) := (encodePlanePast ((e c).past s),encodePast ((e c).inward s) T)
  let H (c : E) := encodePlanePast ((e c).past (s+T))
  have hFm : Measurable F := (measurable_encodePlanePast.comp (hP s)).prodMk ((measurable_encodePast T).comp hI)
  have hHm : Measurable H := measurable_encodePlanePast.comp (hP (s+T))
  have hcR (c : E) : (e c).inward s∈RadTransfer.Cont := by
    have hc := hec c
    have hw : Continuous ((e c).inward s).W := continuous_const.sub ((hc.1.1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    refine ⟨hw,fun i=>?_⟩
    by_cases hi : i=0
    · subst i
      exact hw.sub (hc.2.comp (continuous_const.add NNReal.continuous_coe))
    · simp only [PlaneRay.inward,if_neg hi]
      exact continuous_const
  let g (x : PlanePastCode × RadialCode) := H (Function.invFun F x)
  have hfac (c : E) : H c=g (F c) := by
    let d := Function.invFun F (F c)
    have hd : F d=F c := Function.invFun_eq ⟨c,rfl⟩
    have hp' := encodePlanePast_injectiveOn (continuous_planePast (hec d) s) (continuous_planePast (hec c) s) (congrArg Prod.fst hd)
    have hr : ((e d).inward s).past T=((e c).inward s).past T := by
      have h := congrArg (decodePast ∘ Prod.snd) hd
      simpa only [F,Function.comp_apply,decodePast_encodePast (hcR d),decodePast_encodePast (hcR c)] using h
    change H c=H d
    exact congrArg encodePlanePast (plane_past_eq_of_inward_prefix (heg d) (heg c) s T hp' hr).symm
  letI : StandardBorelSpace (ℕ→ℝ) := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace PCode := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace RealPathCode := StandardBorelSpace.prod
  letI : StandardBorelSpace PlanePastCode := StandardBorelSpace.prod
  letI : StandardBorelSpace (PlanePastCode × RadialCode) := StandardBorelSpace.prod
  obtain ⟨f,hfm,hf⟩ := AeFactor.exists_factor hFm hHm (E:=univ) MeasurableSet.univ (ψ:=g) (fun c _=>hfac c)
  let R (x : PlanePastCode × RadialCode) := decodePlanePast (f x)
  let W (x : PlanePastCode × RadialCode) := -((R x (s+T)).1.arg)
  let J (x : PlanePastCode × RadialCode) := CircleWord.reciprocal (W x) (W x-(R x (s+T)).2.1) p.ρ
  have hRm : Measurable R := measurable_decodePlanePast.comp hfm
  have hWm : Measurable W := (Complex.measurable_arg.comp ((measurable_pi_apply _).comp hRm).fst).neg
  have hx : Measurable (fun x : PlanePastCode × RadialCode=>(R x (s+T)).2.1) := ((measurable_pi_apply (s+(T:ℝ))).comp hRm).snd.fst
  have hJm : Measurable J := (N21_3.measurable_reciprocal p.ρ).comp (hWm.prodMk (hWm.sub hx))
  refine ⟨fun x=>(s+T,R x,J x),measurable_const.prodMk (hRm.prodMk hJm),?_⟩
  filter_upwards [hfull,hPL.2.1] with a ha hg
  let c : E := ⟨encodePlane a,ha⟩
  have hdec : e c=a := decodePlane_encode ⟨N20_0.continuous_of_generated hg.1,hg.2.1⟩
  have hFc : F c=(encodePlanePast (a.past s),encodePast (a.inward s) T) :=
    congrArg (fun b : PlaneRay=>(encodePlanePast (b.past s),encodePast (b.inward s) T)) hdec
  have hR' : R (F c)=a.past (s+T) := by
    dsimp [R]
    rw [← hf c (mem_univ _)]
    change decodePlanePast (encodePlanePast ((e c).past (s+T)))=_
    rw [hdec,decodePlanePast_encode (continuous_planePast ⟨N20_0.continuous_of_generated hg.1,hg.2.1⟩ _)]
  rw [← hFc]
  change (s+T,R (F c),J (F c))=_
  simp [J,W,hR',PlaneRay.record,PlaneRay.initial,PlaneRay.w,PlaneRay.v,PlaneRay.past,fracTurn]

end IGBlueprint.Lib.N21_2
