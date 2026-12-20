import IGBlueprint.Lib.N21_2LaterRecord
import IGBlueprint.Lib.N22_1PosteriorRead

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 N20_0

/-- A continuous ray whose lift is normalized at the anchor time is
uniquely determined by the circle-valued observations. -/
theorem ray_eq_of_circle_anchor {e f : PlaneRay} (he : e∈planeCont) (hf : f∈planeCont)
    (s : ℝ) (hN : e.U s=fracTurn (e.U s)) (hN' : f.U s=fracTurn (f.U s))
    (h : (fun u=>(cis (e.U u),e.X u,e.η u))=(fun u=>(cis (f.U u),f.X u,f.η u))) : e=f := by
  have hc (u : ℝ) := congrFun h u
  have heq : e.U s=f.U s := by
    rw [hN,hN'];exact congrArg Complex.arg (congrArg Prod.fst (hc s))
  let U (x : ℝ) := (e.U x:ℂ)*Complex.I
  let V (x : ℝ) := (f.U x:ℂ)*Complex.I
  have hUc : Continuous U := (Complex.continuous_ofReal.comp he.1.1).mul continuous_const
  have hVc : Continuous V := (Complex.continuous_ofReal.comp hf.1.1).mul continuous_const
  have hUV := Complex.isCoveringMap_exp.eq_of_comp_eq hUc hVc
    (funext fun x=>Subtype.ext (congrArg Prod.fst (hc x))) s (by simp [U,V,heq])
  have hu : e.U=f.U := funext fun x=>by
    have hh := congrArg Complex.im (congrFun hUV x)
    simpa [U,V,Complex.mul_im] using hh
  have hx : e.X=f.X := funext fun x=>congrArg (fun z : ℂ × ℝ × ℂ =>z.2.1) (hc x)
  have heta : e.η=f.η := funext fun x=>congrArg (fun z : ℂ × ℝ × ℂ =>z.2.2) (hc x)
  cases e;cases f;cases hu;cases hx;cases heta;rfl

/-- Jointly Borel continuous-driver lifting, with the phase fixed at the
supplied observation time. The domain of the inverse is coded in a
standard Borel space. -/
theorem exists_past_lift : ∃ D : ℝ×PlanePast→PlaneRay,Measurable D ∧
    ∀ (s : ℝ) (e : PlaneRay),e∈planeCont → e.U s=fracTurn (e.U s) →
      D (s,fun u=>(cis (e.U u),e.X u,e.η u))=e := by
  let E : Set (ℝ×PlaneCode) := {c | encodePlane (decodePlane c.2)=c.2 ∧
    (decodePlane c.2).U c.1=fracTurn ((decodePlane c.2).U c.1)}
  have hD : Measurable (fun c : ℝ×PlaneCode=>decodePlane c.2) := measurable_decodePlane.comp measurable_snd
  have hEval := (measurable_planeEval hD (fun c=>decodePlane_cont c.2) measurable_fst).1
  have hmFrac : Measurable fracTurn := Complex.measurable_arg.comp N21_3.continuous_cis.measurable
  have hE : MeasurableSet E := (measurableSet_eq_fun (measurable_encodePlane.comp hD) measurable_snd).inter
    (measurableSet_eq_fun hEval (hmFrac.comp hEval))
  let e (c : E) := decodePlane c.1.2
  have hem : Measurable e := measurable_decodePlane.comp measurable_snd |>.comp measurable_subtype_coe
  let H (c : E) : PlanePast := fun u=>(cis ((e c).U u),(e c).X u,(e c).η u)
  have hH : Measurable H := by
    apply Measurable.of_eval
    intro u
    have hv := measurable_planeEval hem (fun c=>decodePlane_cont c.1.2) (measurable_const : Measurable (fun _ : E=>u))
    exact (N21_3.continuous_cis.measurable.comp hv.1).prodMk (hv.2.1.prodMk hv.2.2)
  let G (c : E) := (c.1.1,encodePlanePast (H c))
  have hG : Measurable G := (measurable_fst.comp measurable_subtype_coe).prodMk (measurable_encodePlanePast.comp hH)
  have hC (c : E) : Continuous (H c) := (N21_3.continuous_cis.comp (decodePlane_cont c.1.2).1.1).prodMk
    ((decodePlane_cont c.1.2).2.prodMk (decodePlane_cont c.1.2).1.2)
  have hi : Function.Injective G := by
    intro c d h
    have ht : c.1.1=d.1.1 := congrArg (fun z : ℝ × PlanePastCode => z.1) h
    have hHd : H c=H d := encodePlanePast_injectiveOn (hC c) (hC d) (congrArg (fun z : ℝ × PlanePastCode => z.2) h)
    have he := ray_eq_of_circle_anchor (decodePlane_cont c.1.2) (decodePlane_cont d.1.2) c.1.1 c.2.2
      (ht.symm ▸ d.2.2) hHd
    apply Subtype.ext
    exact Prod.ext ht (c.2.1.symm.trans ((congrArg encodePlane he).trans d.2.1))
  have hne : E.Nonempty := by
    let f : PlaneRay := ⟨fun _=>0,fun _=>0,fun _=>0⟩
    have hf : f∈planeCont := ⟨⟨continuous_const,continuous_const⟩,continuous_const⟩
    refine ⟨(0,encodePlane f),?_⟩
    change encodePlane (decodePlane (encodePlane f))=encodePlane f ∧
      (decodePlane (encodePlane f)).U 0=fracTurn ((decodePlane (encodePlane f)).U 0)
    rw [decodePlane_encode hf]
    simp [f,fracTurn,cis]
  letI : Nonempty E := hne.to_subtype
  letI : StandardBorelSpace (ℕ→ℝ) := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace InteractingSLE.Sec2.Assembly.PCode := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace RealPathCode := StandardBorelSpace.prod
  letI : StandardBorelSpace PlaneCode := StandardBorelSpace.prod
  letI : StandardBorelSpace PlanePastCode := StandardBorelSpace.prod
  letI : StandardBorelSpace (ℝ×PlaneCode) := StandardBorelSpace.prod
  letI : StandardBorelSpace E := hE.standardBorel
  letI : StandardBorelSpace (ℝ×PlanePastCode) := StandardBorelSpace.prod
  letI : MeasurableSpace.CountablySeparated InteractingSLE.Sec2.Assembly.PCode := inferInstance
  letI : MeasurableSpace.CountablySeparated RealPathCode := inferInstance
  letI : MeasurableSpace.CountablySeparated PlaneCode := inferInstance
  letI : MeasurableSpace.CountablySeparated PlanePastCode := inferInstance
  letI : MeasurableSpace.CountablyGenerated (ℝ×PlanePastCode) := countablyGenerated_of_standardBorel
  letI : MeasurableSingletonClass (ℝ×PlanePastCode) := measurableSingleton_of_standardBorel
  letI : MeasurableSpace.SeparatesPoints (ℝ×PlanePastCode) := MeasurableSpace.separatesPoints_of_measurableSingletonClass
  letI : MeasurableSpace.CountablySeparated (ℝ×PlanePastCode) := MeasurableSpace.countablySeparated_of_separatesPoints
  let emb := hG.measurableEmbedding hi
  let D (z : ℝ×PlanePast) := e (emb.invFun (z.1,encodePlanePast z.2))
  refine ⟨D,hem.comp (emb.measurable_invFun.comp (measurable_fst.prodMk (measurable_encodePlanePast.comp measurable_snd))),?_⟩
  intro s a ha hn
  let c : E := ⟨(s,encodePlane a),by change encodePlane (decodePlane (encodePlane a))=encodePlane a ∧ _;rw [decodePlane_encode ha];exact ⟨rfl,hn⟩⟩
  have hdec : e c=a := decodePlane_encode ha
  have hGc : G c=(s,encodePlanePast (fun u=>(cis (a.U u),a.X u,a.η u))) := by
    change (s,encodePlanePast (fun u=>(cis ((e c).U u),(e c).X u,(e c).η u)))=_
    rw [hdec]
  change e (emb.invFun (s,encodePlanePast (fun u=>(cis (a.U u),a.X u,a.η u))))=a
  rw [←hGc,emb.leftInverse_invFun c,hdec]

end IGBlueprint.Lib.N22_1
