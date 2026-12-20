import IGBlueprint.Lib.N24_4Prescription
import IGBlueprint.Lib.N21_3GoodGap
import IGBlueprint.Lib.N20_0RecordMeas
import InteractingSLE.Spec.Sec2.RestartMarkov

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0 N24_4 QuantumZipper.StrongMarkov

theorem admissible_cont {e : PlaneRay} (he : e.admissible) : e∈planeCont := by
  have hU : Continuous e.U := continuous_iff_continuousAt.2 fun u=>
    ((he.2 (u+1)).1.2.1).continuousAt (Iic_mem_nhds (by linarith))
  have hη : Continuous e.η := N24_5Ray.continuous_eta (fun T=>(he.2 T).1)
  exact ⟨⟨hU,hη⟩,continuous_X_of_admissible he⟩

theorem planeContinuous_eq_of_admissible {e : PlaneRay} (he : e.admissible) : planeContinuous e=e :=
  if_pos (admissible_cont he)

theorem measurable_centerValue (p : Seed) (u : ℝ) : Measurable fun e=>centerValue e p u := by
  have hU := (measurable_pi_apply u).comp measurable_planeU
  have hX := (measurable_pi_apply u).comp measurable_planeX
  simp only [centerValue_explicit,PlaneRay.V]
  fun_prop

def actualNoise (p : Seed) (u : ℝ) (x : PlanePair p) : ℝ :=
  centerValue (planeContinuous x.1) p u-centerValue (planeContinuous x.1) p 0

theorem measurable_actualNoise (p : Seed) (u : ℝ) : Measurable (actualNoise p u) :=
  ((measurable_centerValue p u).sub (measurable_centerValue p 0)).comp
    (measurable_planeContinuous.comp measurable_fst)

theorem continuous_actualNoise (p : Seed) (x : PlanePair p) : Continuous fun u=>actualNoise p u x := by
  have hc := planeContinuous_cont x.1
  have hU : Continuous (planeContinuous x.1).U := hc.1.1
  have hX : Continuous (planeContinuous x.1).X := hc.2
  unfold actualNoise
  simp only [centerValue_explicit,PlaneRay.V]
  fun_prop

theorem actualNoise_zero (p : Seed) (x : PlanePair p) : actualNoise p 0 x=0 := sub_self _

theorem centerValue_view_increment (p : Seed) (e : PlaneRay) (s u : ℝ) :
    centerValue (e.viewedAt s) p u-centerValue (e.viewedAt s) p 0 =
      centerValue e p (s+u)-centerValue e p s := by
  simp only [centerValue_explicit,PlaneRay.V,PlaneRay.viewedAt,zero_add,sub_self,add_zero]
  rw [add_comm u s]
  ring

theorem measurable_fixed_record (p : Seed) (s : ℝ) :
    Measurable (fun e : PlaneRay=>e.record p.ρ s) := by
  have hU := (measurable_pi_apply s).comp measurable_planeU
  have hX := (measurable_pi_apply s).comp measurable_planeX
  have hw : Measurable (fun e : PlaneRay=>e.w s) :=
    (Complex.measurable_arg.comp (N21_2.continuous_cis.measurable.comp hU)).neg
  have hV : Measurable (fun e : PlaneRay=>e.v s) := hw.sub hX
  exact measurable_const.prodMk ((measurable_past s).prodMk ((measurable_reciprocal p.ρ).comp (hw.prodMk hV)))

/-- The bilateral continuous center noise has Brownian increments after
every real cut, independent of the complete marked record at that cut. -/
theorem actualNoise_cut {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (s : ℝ) :
    IsBrownianReal (fun t : ℝ≥0=>fun x=>actualNoise p (s+t) x-actualNoise p s x) J ∧
    IndepFun (fun x : PlanePair p=>x.1.record p.ρ s)
      (fun (x : PlanePair p) (t : ℝ≥0)=>actualNoise p (s+t) x-actualNoise p s x) J := by
  haveI := hJ.1
  let Q := J.map (rescale p s)
  have hQ := prescription_view_admissible hp s hJ
  haveI := hQ.1
  have hT := rescale_preserving hp s J
  obtain ⟨L,hLm,hLc,hLe,hB⟩ := isFilteredBrownianReal_center hQ (N21_2.seed_r_pos hp)
  have hL := ae_center_real_increments hp hQ hLc hLe
  let B (t : ℝ≥0) (y : PlanePair p) := L t y-L 0 y
  let F (y : PlanePair p) := changeRecord (-s) (y.1.record p.ρ 0)
  let G (y : PlanePair p) (t : ℝ≥0) := B t y
  have hG : Measurable G := Measurable.of_eval fun t=>(hLm t).sub (hLm 0)
  have hF0 : Measurable (fun y : PlanePair p=>y.1.record p.ρ 0) := (measurable_fixed_record p 0).comp measurable_fst
  have hF : Measurable F := (measurable_changeRecord (-s)).comp hF0
  have hFm : Measurable[recFiltNN Q p.ρ 0] F :=
    measurable_readSigma Q (measurable_changeRecord (-s)) hF (fun _=>rfl)
  have hi : IndepFun F G Q := by
    have hh := InteractingSLE.Sec2.Restart.indep_future hB 0
    have he : smPath B (fun _=>0)=G := by
      funext y t
      simp [smPath,smShift,B,G]
    rw [he] at hh
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hh hFm.comap_le
  let R (x : PlanePair p) := x.1.record p.ρ s
  let H (x : PlanePair p) (t : ℝ≥0) := actualNoise p (s+t) x-actualNoise p s x
  have hR : Measurable R := (measurable_fixed_record p s).comp measurable_fst
  have hH : Measurable H := Measurable.of_eval fun t=>(measurable_actualNoise p _).sub (measurable_actualNoise p _)
  have heF : F ∘ rescale p s =ᵐ[J] R := by
    filter_upwards [hJ.2.2.1] with x hx
    have hh := record_view (x.1.viewedAt s) (-s) s p.ρ
    rw [show s + -s=0 by ring,undo_viewed hx.1 s] at hh
    exact hh.symm
  have heG : G ∘ rescale p s =ᵐ[J] H := by
    filter_upwards [hJ.2.2.1,hT.quasiMeasurePreserving.ae hL] with x hx hLx
    funext t
    change L t (rescale p s x)-L 0 (rescale p s x)=_
    rw [hLx t t.2]
    change centerValue (x.1.viewedAt s) p t-centerValue (x.1.viewedAt s) p 0=_
    rw [centerValue_view_increment]
    simp [H,actualNoise,planeContinuous_eq_of_admissible hx]
  refine ⟨⟨?_,ae_of_all _ fun x=>((continuous_actualNoise p x).comp
      (continuous_const.add NNReal.continuous_coe)).sub continuous_const⟩,?_⟩
  · refine ⟨fun I=>?_⟩
    have hh := (hB.1.toIsPreBrownianReal.hasLaw I).comp hT.hasLaw
    apply hh.congr
    filter_upwards [heG] with x hx
    exact congrArg I.restrict hx.symm
  · have hh := hi.map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable
    change (J.map (rescale p s)).map (fun y=>(F y,G y))=((J.map (rescale p s)).map F).prod ((J.map (rescale p s)).map G) at hh
    rw [Measure.map_map (hF.prodMk hG) hT.measurable,
      Measure.map_map hF hT.measurable,Measure.map_map hG hT.measurable] at hh
    apply (indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hH.aemeasurable).2
    convert hh using 1
    · exact Measure.map_congr (heF.prodMk heG).symm
    · rw [Measure.map_congr heF,Measure.map_congr heG]

end IGBlueprint.Lib.N21_3
