import IGBlueprint.Lib.N21_2PlaneRecordInjective
import IGBlueprint.Lib.N21_2PhysicalCut

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair

abbrev PlanePast := ℝ → ℂ × ℝ × ℂ
abbrev PlanePastCode := RealPathCode × PlaneCode

def encodePlanePast (f : PlanePast) : PlanePastCode :=
  (encodeRealPath (fun u=>(f u).1.re),encodeRealPath (fun u=>(f u).1.im),encodeRealPath (fun u=>(f u).2.1),
    encodeRealPath (fun u=>(f u).2.2.re),encodeRealPath (fun u=>(f u).2.2.im))

theorem measurable_encodePlanePast : Measurable encodePlanePast :=
  (measurable_encodeRealPath.comp (Measurable.of_eval fun u=>Complex.measurable_re.comp (measurable_pi_apply u).fst)).prodMk
    ((measurable_encodeRealPath.comp (Measurable.of_eval fun u=>Complex.measurable_im.comp (measurable_pi_apply u).fst)).prodMk
      ((measurable_encodeRealPath.comp (Measurable.of_eval fun u=>(measurable_pi_apply u).snd.fst)).prodMk
        ((measurable_encodeRealPath.comp (Measurable.of_eval fun u=>Complex.measurable_re.comp (measurable_pi_apply u).snd.snd)).prodMk
          (measurable_encodeRealPath.comp (Measurable.of_eval fun u=>Complex.measurable_im.comp (measurable_pi_apply u).snd.snd)))))

theorem encodePlanePast_injectiveOn : InjOn encodePlanePast {f | Continuous f} := by
  intro f hf g hg h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun z : PlanePastCode=>z.2.1) h
  have h3 := congrArg (fun z : PlanePastCode=>z.2.2.1) h
  have h4 := congrArg (fun z : PlanePastCode=>z.2.2.2.1) h
  have h5 := congrArg (fun z : PlanePastCode=>z.2.2.2.2) h
  funext u
  have hh1 := congrFun (congrArg decodeRealPath h1) u
  have hh2 := congrFun (congrArg decodeRealPath h2) u
  have hh3 := congrFun (congrArg decodeRealPath h3) u
  have hh4 := congrFun (congrArg decodeRealPath h4) u
  have hh5 := congrFun (congrArg decodeRealPath h5) u
  have hf' : Continuous f := hf
  have hg' : Continuous g := hg
  have hf1 : Continuous (fun u : ℝ=>(f u).1.re) := Complex.continuous_re.comp hf'.fst
  have hg1 : Continuous (fun u : ℝ=>(g u).1.re) := Complex.continuous_re.comp hg'.fst
  change decodeRealPath (encodeRealPath (fun u=>(f u).1.re)) u=decodeRealPath (encodeRealPath (fun u=>(g u).1.re)) u at hh1
  rw [decodeRealPath_encode hf1,decodeRealPath_encode hg1] at hh1
  have hf2 : Continuous (fun u : ℝ=>(f u).1.im) := Complex.continuous_im.comp hf'.fst
  have hg2 : Continuous (fun u : ℝ=>(g u).1.im) := Complex.continuous_im.comp hg'.fst
  change decodeRealPath (encodeRealPath (fun u=>(f u).1.im)) u=decodeRealPath (encodeRealPath (fun u=>(g u).1.im)) u at hh2
  rw [decodeRealPath_encode hf2,decodeRealPath_encode hg2] at hh2
  simp only [encodePlanePast,decodeRealPath_encode hf'.snd.fst,decodeRealPath_encode hg'.snd.fst] at hh3
  have hf4 : Continuous (fun u : ℝ=>(f u).2.2.re) := Complex.continuous_re.comp hf'.snd.snd
  have hg4 : Continuous (fun u : ℝ=>(g u).2.2.re) := Complex.continuous_re.comp hg'.snd.snd
  change decodeRealPath (encodeRealPath (fun u=>(f u).2.2.re)) u=decodeRealPath (encodeRealPath (fun u=>(g u).2.2.re)) u at hh4
  rw [decodeRealPath_encode hf4,decodeRealPath_encode hg4] at hh4
  have hf5 : Continuous (fun u : ℝ=>(f u).2.2.im) := Complex.continuous_im.comp hf'.snd.snd
  have hg5 : Continuous (fun u : ℝ=>(g u).2.2.im) := Complex.continuous_im.comp hg'.snd.snd
  change decodeRealPath (encodeRealPath (fun u=>(f u).2.2.im)) u=decodeRealPath (encodeRealPath (fun u=>(g u).2.2.im)) u at hh5
  rw [decodeRealPath_encode hf5,decodeRealPath_encode hg5] at hh5
  exact Prod.ext (Complex.ext hh1 hh2) (Prod.ext hh3 (Complex.ext hh4 hh5))

theorem continuous_planePast {e : PlaneRay} (he : N20_0.planeCont e) (s : ℝ) : Continuous (e.past s) := by
  exact ((N21_3.continuous_cis.comp (he.1.1.comp (continuous_id.min continuous_const))).prodMk
    ((he.2.comp (continuous_id.min continuous_const)).prodMk (he.1.2.comp (continuous_id.min continuous_const))))

/-- Reconstruction of the whole ray from the continuous past and the
radial continuation at a deterministic cut, through countable codes. -/
theorem exists_plane_cut_decoder (p : Seed) (hp : p.good) (s : ℝ) :
    ∃ f : PlanePastCode × RadialCode→PlaneRay,Measurable f ∧
      ∀ᵐ e∂p.rayLaw,f (encodePlanePast (e.past s),encodeRadial (e.inward s))=e := by
  obtain ⟨E,hE,hGood,hfull⟩ := exists_good_plane_codes p hp
  let E' := E∩{c | encodePlane (decodePlane c)=c}
  have hE' : MeasurableSet E' := hE.inter (measurableSet_eq_fun (measurable_encodePlane.comp measurable_decodePlane) measurable_id)
  have hPL := N21_3.rayLaw_planeLaw p hp
  letI := hPL.1
  have hfull' : ∀ᵐ e∂p.rayLaw,encodePlane e∈E' := by
    filter_upwards [hfull,hPL.2.1] with e hE hgen
    exact ⟨hE,congrArg encodePlane (decodePlane_encode ⟨N20_0.continuous_of_generated hgen.1,hgen.2.1⟩)⟩
  have hne : E'.Nonempty := by
    obtain ⟨e,he⟩ := hfull'.exists
    exact ⟨encodePlane e,he⟩
  letI : Nonempty E' := hne.to_subtype
  letI : StandardBorelSpace E' := hE'.standardBorel
  let e (c : E') := decodePlane c.1
  have hem : Measurable e := measurable_decodePlane.comp measurable_subtype_coe
  have hec (c : E') : N20_0.planeCont (e c) := decodePlane_cont c.1
  let F (c : E') := (encodePlanePast ((e c).past s),encodeRadial ((e c).inward s))
  have hP : Measurable (fun c : E'=>(e c).past s) :=
    measurable_snd.fst.comp (N20_0.measurable_record_of_cont hem hec measurable_const p.ρ)
  have hI := N20_0.measurable_inward_of_cont hem hec (s:=fun _=>s) measurable_const
  have hFm : Measurable F := (measurable_encodePlanePast.comp hP).prodMk (measurable_encodeRadial.comp hI)
  have hcR (c : E') : (e c).inward s∈IGBlueprint.Lib.RadTransfer.Cont := by
    have hc := hec c
    have hw : Continuous ((e c).inward s).W := continuous_const.sub ((hc.1.1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    refine ⟨hw,fun i=>?_⟩
    by_cases hi : i=0
    · subst i
      exact hw.sub (hc.2.comp (continuous_const.add NNReal.continuous_coe))
    · simp only [PlaneRay.inward,if_neg hi]
      exact continuous_const
  have hFi : Function.Injective F := by
    intro c d h
    have hP' := encodePlanePast_injectiveOn (continuous_planePast (hec c) s) (continuous_planePast (hec d) s) (congrArg Prod.fst h)
    have hI' : (e c).inward s=(e d).inward s := by
      have hh := congrArg (decodeRadial ∘ Prod.snd) h
      simpa only [Function.comp_apply,F,decodeRadial_encode (hcR c),decodeRadial_encode (hcR d)] using hh
    have heq := plane_eq_of_past_inward (hGood _ c.2.1).1 (hGood _ d.2.1).1
      (hGood _ c.2.1).2.2 (hGood _ d.2.1).2.2 s hP' hI'
    apply Subtype.ext
    exact c.2.2.symm.trans ((congrArg encodePlane heq).trans d.2.2)
  letI : StandardBorelSpace (ℕ→ℝ) := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace InteractingSLE.Sec2.Assembly.PCode := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace RealPathCode := StandardBorelSpace.prod
  letI : StandardBorelSpace PlanePastCode := StandardBorelSpace.prod
  letI : StandardBorelSpace (PlanePastCode × RadialCode) := StandardBorelSpace.prod
  let emb := hFm.measurableEmbedding hFi
  let f : PlanePastCode × RadialCode→PlaneRay := e ∘ emb.invFun
  refine ⟨f,hem.comp emb.measurable_invFun,?_⟩
  filter_upwards [hfull',hPL.2.1] with a ha hg
  let c : E' := ⟨encodePlane a,ha⟩
  have hdec : e c=a := decodePlane_encode ⟨N20_0.continuous_of_generated hg.1,hg.2.1⟩
  have hFc : F c=(encodePlanePast (a.past s),encodeRadial (a.inward s)) :=
    congrArg (fun b : PlaneRay=>(encodePlanePast (b.past s),encodeRadial (b.inward s))) hdec
  rw [← hFc]
  change e (emb.invFun (F c))=a
  rw [emb.leftInverse_invFun c]
  exact hdec

end IGBlueprint.Lib.N21_2
