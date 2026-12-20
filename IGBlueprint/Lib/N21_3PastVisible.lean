import IGBlueprint.Lib.N21_3VisiblePast

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0

theorem visible_gap_read_phasePast {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) {s t : ℝ} (hst : s ≤ t) :
    Measurable[readSigma J (actualPhasePast p t)] (fun x : PlanePair p=>(visibleRay p x.1).X s) := by
  haveI := hJ.1
  have hm : Measurable (fun x : PlanePair p=>(visibleRay p x.1).X s) :=
    (measurable_pi_apply s).comp (measurable_planeX.comp ((measurable_visibleRay p).comp measurable_fst))
  by_cases hr : p.ρ=0
  · simpa [visibleRay,hr,PlaneRay.forget] using (measurable_const : Measurable[readSigma J (actualPhasePast p t)] (fun _ : PlanePair p=>(0:ℝ)))
  have hu : uu p≠0 := by unfold uu;exact div_ne_zero hr (by positivity [hp.1])
  have hObs : Measurable[readSigma J (actualPhasePast p t)] (actualPhasePast p t) := by
    intro A hA
    exact MeasurableSpace.measurableSet_generateFrom ⟨measurable_actualPhasePast p t hA,_,⟨A,hA,rfl⟩,ae_of_all _ fun _=>Iff.rfl⟩
  have hB : Measurable[readSigma J (actualPhasePast p t)] (pastNoiseRead (actualNoise p) s) := by
    refine (@measurable_pi_iff (PlanePair p) ℝ (fun _=>ℝ) (readSigma J (actualPhasePast p t)) _ _).2 ?_
    intro v
    have h1 : Measurable[readSigma J (actualPhasePast p t)] (fun x : PlanePair p=> (actualPhasePast p t x).1 (min s v)) :=
      (measurable_pi_apply _).comp hObs.fst
    have h2 : Measurable[readSigma J (actualPhasePast p t)] (fun x : PlanePair p=> (actualPhasePast p t x).1 s) :=
      (measurable_pi_apply _).comp hObs.fst
    convert h1.sub h2 using 1
    funext x
    simp only [actualPhasePast,pastNoiseRead,min_eq_right (min_le_left s v |>.trans hst),min_eq_right hst,Pi.sub_apply]
    ring
  have hGap := measurable_pastGapRead (q:=p.q) (μ:=p.μ) hp.2 (continuous_actualNoise p) s
  rw [entrancePastSpace_eq_read] at hGap
  apply measurable_read_congr (P:=J) (F:=actualPhasePast p t) hm (hGap.mono hB.comap_le le_rfl)
  have hA := ae_actual_gap_pullback hp hu hJ
  have hG := ae_pastGapRead_eq (q:=p.q) (μ:=p.μ) hp.2 (measurable_actualNoise p) (continuous_actualNoise p)
    (fun n=>(actualNoise_cut hp hJ (-(n:ℝ))).1) s
  filter_upwards [hA,hG] with x hx hy
  simpa [visibleRay,hr,hx] using hy.symm

def visiblePastDriver (p : Seed) (t : ℝ) (x : PlanePair p) (u : ℝ) :=
  phaseAngle (phaseCircle p t x)+(pastNoiseRead (actualNoise p) t x u-p.b*(min t u-t))/(cc p+uu p)-
    p.ρ/(p.ρ+2)*(visibleRay p x.1).X (min t u)

theorem visiblePastDriver_cont {p : Seed} {x : PlanePair p} (hx : x.1.admissible) (t : ℝ) :
    Continuous (visiblePastDriver p t x) := by
  have hc := visibleRay_cont (p:=p) hx
  have hB := continuous_actualNoise p x
  have hX := hc.2
  unfold visiblePastDriver pastNoiseRead
  fun_prop

theorem visiblePastDriver_cis {p : Seed} (hp : p.good) {x : PlanePair p}
    (hx : x.1.admissible) {u t : ℝ} (hut : u ≤ t) :
    cis (visiblePastDriver p t x u)=cis (x.1.U u) := by
  have hd := (dd_pos p hp).ne'
  have h := phaseReal_increment hp (e:=x.1) t u
  have he : (actualNoise p u x-actualNoise p t x-p.b*(u-t))/(cc p+uu p)=phaseReal p x.1 u-phaseReal p x.1 t := by
    apply (div_eq_iff hd).2
    simp only [actualNoise,planeContinuous_eq_of_admissible hx]
    linarith only [h]
  have hphase : (phaseAngle (phaseCircle p t x) : AddCircle fullTurn)=(phaseReal p x.1 t:AddCircle fullTurn) := phaseAngle_coe _
  have hX : p.ρ/(p.ρ+2)*(visibleRay p x.1).X u=p.ρ/(p.ρ+2)*x.1.X u := by
    by_cases hr : p.ρ=0 <;> simp [visibleRay,hr]
  have hc : (visiblePastDriver p t x u : AddCircle fullTurn)=(x.1.U u:AddCircle fullTurn) := by
    unfold visiblePastDriver pastNoiseRead
    rw [min_eq_right hut,he,hX,AddCircle.coe_sub,AddCircle.coe_add,hphase,← AddCircle.coe_add,
      add_sub_cancel,phaseReal,AddCircle.coe_add,add_sub_cancel_right]
  simpa only [circlePhase_coe] using congrArg circlePhase hc

theorem visible_record_read_phasePast {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (t : ℝ) :
    Measurable[readSigma J (actualPhasePast p t)] (VisibleRecord p t) := by
  have hUm (u : ℝ) : Measurable (fun x : PlanePair p=>cis ((visibleRay p x.1).U u)) :=
    N21_2.continuous_cis.measurable.comp ((measurable_pi_apply u).comp (measurable_planeU.comp ((measurable_visibleRay p).comp measurable_fst)))
  have hηm (u : ℝ) : Measurable (fun x : PlanePair p=>(visibleRay p x.1).η u) :=
    (measurable_pi_apply u).comp (measurable_planeη.comp ((measurable_visibleRay p).comp measurable_fst))
  have hObs : Measurable[readSigma J (actualPhasePast p t)] (actualPhasePast p t) := by
    intro A hA
    exact MeasurableSpace.measurableSet_generateFrom ⟨measurable_actualPhasePast p t hA,_,⟨A,hA,rfl⟩,ae_of_all _ fun _=>Iff.rfl⟩
  have hV : Measurable[readSigma J (actualPhasePast p t)] (visiblePastDriver p t) := by
    refine (@measurable_pi_iff (PlanePair p) ℝ (fun _=>ℝ) (readSigma J (actualPhasePast p t)) _ _).2 ?_
    intro u
    exact ((measurable_phaseAngle.comp hObs.snd).add (((measurable_pi_apply u).comp hObs.fst).sub_const _ |>.div_const _)).sub
      (measurable_const.mul (visible_gap_read_phasePast hp hJ (min_le_left t u)))
  have hU (u : ℝ) (hu : u ≤ t) : Measurable[readSigma J (actualPhasePast p t)] (fun x : PlanePair p=>cis ((visibleRay p x.1).U u)) := by
    apply measurable_read_congr (P:=J) (F:=actualPhasePast p t) (hUm u)
      (N21_2.continuous_cis.measurable.comp ((measurable_pi_apply u).comp hV))
    filter_upwards [hJ.2.2.1] with x hx
    simp only [Function.comp_apply]
    rw [visiblePastDriver_cis hp hx hu]
    by_cases hr : p.ρ=0 <;> simp [visibleRay,hr,PlaneRay.forget]
  have hη (u : ℝ) (hu : u ≤ t) : Measurable[readSigma J (actualPhasePast p t)] (fun x : PlanePair p=>(visibleRay p x.1).η u) := by
    apply measurable_read_congr (P:=J) (F:=actualPhasePast p t) (hηm u)
      ((measurable_exteriorTipM u).comp hV)
    filter_upwards [hJ.2.2.1] with x hx
    have he := exteriorTipM_of_prefix (fun T=>(hx.2 T).1) (visiblePastDriver_cont hx t)
      (fun r hr=>visiblePastDriver_cis hp hx (hr.trans hu))
    simp only [Function.comp_apply]
    rw [he]
    by_cases hr : p.ρ=0 <;> simp [visibleRay,hr,PlaneRay.forget]
  have hP : Measurable[readSigma J (actualPhasePast p t)] (fun x : PlanePair p=>(visibleRay p x.1).past t) := by
    refine (@measurable_pi_iff (PlanePair p) ℝ (fun _=>ℂ × ℝ × ℂ) (readSigma J (actualPhasePast p t)) _ _).2 ?_
    intro u
    exact (hU _ (min_le_right u t)).prodMk
      ((visible_gap_read_phasePast hp hJ (min_le_right u t)).prodMk (hη _ (min_le_right u t)))
  have hw : Measurable[readSigma J (actualPhasePast p t)] (fun x : PlanePair p=>(visibleRay p x.1).w t) :=
    (Complex.measurable_arg.comp (hU t le_rfl)).neg
  have hv : Measurable[readSigma J (actualPhasePast p t)] (fun x : PlanePair p=>(visibleRay p x.1).v t) :=
    hw.sub (visible_gap_read_phasePast hp hJ (le_refl t))
  change Measurable[readSigma J (actualPhasePast p t)] (fun x : PlanePair p=>(visibleRay p x.1).record p.ρ t)
  exact measurable_const.prodMk (hP.prodMk ((measurable_reciprocal p.ρ).comp (hw.prodMk hv)))

end IGBlueprint.Lib.N21_3
