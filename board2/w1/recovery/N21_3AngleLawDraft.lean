import IGBlueprint.Lib.N21_3PhaseJoint
import IGBlueprint.Lib.N21_3GapPullback
import IGBlueprint.Lib.N20_0TraceRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0

def gapRead (p : Seed) (b : BilateralPath) : ℝ→ℝ :=
  if p.ρ=0 then fun _=>0 else entranceGap p.q p.ρ p.μ bilateralCoordinate b

theorem measurable_gapRead (p : Seed) (hp : p.good) : Measurable (gapRead p) := by
  unfold gapRead
  split_ifs
  · exact measurable_const
  · exact measurable_entranceGap hp.2 measurable_bilateralCoordinate (fun b=>b.2)

def rawLift (p : Seed) (z : BilateralPath × AddCircle fullTurn) (t : ℝ) :=
  phaseAngle z.2+(z.1.1 t-p.b*t)/(cc p+uu p)-p.ρ/(p.ρ+2)*gapRead p z.1 t

def angleRead (p : Seed) (z : BilateralPath × AddCircle fullTurn) : (ℝ→ℝ)×(ℝ→ℝ) :=
  (fun t=>fracTurn (rawLift p z 0)+rawLift p z t-rawLift p z 0,gapRead p z.1)

theorem measurable_angleRead (p : Seed) (hp : p.good) : Measurable (angleRead p) := by
  have hraw (t : ℝ) : Measurable (fun z=>rawLift p z t) := by
    unfold rawLift
    have hB := (measurable_bilateralCoordinate t).comp
      (measurable_fst : Measurable (Prod.fst : BilateralPath × AddCircle fullTurn→BilateralPath))
    have hG := (measurable_pi_apply t).comp ((measurable_gapRead p hp).comp
      (measurable_fst : Measurable (Prod.fst : BilateralPath × AddCircle fullTurn→BilateralPath)))
    exact ((measurable_phaseAngle.comp measurable_snd).add ((hB.sub_const _).div_const _)).sub (measurable_const.mul hG)
  have hf : Measurable fracTurn := Complex.measurable_arg.comp N21_2.continuous_cis.measurable
  exact (Measurable.of_eval fun t=>((hf.comp (hraw 0)).add (hraw t)).sub (hraw 0)).prodMk
    ((measurable_gapRead p hp).comp measurable_fst)

theorem ae_angleRead_actual {p : Seed} (hp : p.good) {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) :
    ∀ᵐ x∂J, angleRead p (toBilateralPath (actualNoise p) (continuous_actualNoise p) x,phaseCircle p 0 x)=
      (x.1.U,if p.ρ=0 then fun _=>0 else x.1.X) := by
  have hG : ∀ᵐ x∂J,gapRead p (toBilateralPath (actualNoise p) (continuous_actualNoise p) x)=
      if p.ρ=0 then fun _=>0 else x.1.X := by
    by_cases hr : p.ρ=0
    · exact ae_of_all _ fun x=>by simp [gapRead,hr]
    · have hu : uu p≠0 := by unfold uu;exact div_ne_zero hr (by positivity [hp.1])
      filter_upwards [ae_actual_gap_pullback hp hu hJ] with x hx
      simp only [gapRead,if_neg hr,entranceGap_toBilateralPath,← hx]
  filter_upwards [hJ.2.2.1,hG] with x hx hGx
  let z := (toBilateralPath (actualNoise p) (continuous_actualNoise p) x,phaseCircle p 0 x)
  have hGcoeff (t : ℝ) : p.ρ/(p.ρ+2)*gapRead p z.1 t=p.ρ/(p.ρ+2)*x.1.X t := by
    change p.ρ/(p.ρ+2)*gapRead p (toBilateralPath (actualNoise p) (continuous_actualNoise p) x) t=_
    rw [hGx]
    by_cases hr : p.ρ=0 <;> simp [hr]
  have hphase : ((phaseAngle z.2:ℝ):AddCircle fullTurn)=((phaseReal p x.1 0:ℝ):AddCircle fullTurn) :=
    phaseAngle_coe _
  have hraw (t : ℝ) : rawLift p z t=phaseAngle z.2+(actualNoise p t x-p.b*t)/(cc p+uu p)-
      p.ρ/(p.ρ+2)*x.1.X t := by
    unfold rawLift
    rw [hGcoeff]
    rfl
  have hraw0 : rawLift p z 0=phaseAngle z.2-p.ρ/(p.ρ+2)*x.1.X 0 := by
    rw [hraw,actualNoise_zero]
    ring
  have hcircle : (rawLift p z 0:AddCircle fullTurn)=(x.1.U 0:AddCircle fullTurn) := by
    rw [hraw0,AddCircle.coe_sub,hphase,phaseReal,AddCircle.coe_add,add_sub_cancel_right]
  have hcis := congrArg circlePhase hcircle
  simp only [circlePhase_coe] at hcis
  have hfrac : fracTurn (rawLift p z 0)=x.1.U 0 :=
    (congrArg Complex.arg hcis).trans hx.1.symm
  apply Prod.ext
  · funext t
    change fracTurn (rawLift p z 0)+rawLift p z t-rawLift p z 0=x.1.U t
    rw [hfrac,hraw t,hraw0]
    have hh := phaseReal_increment hp (e:=x.1) 0 t
    have hd := (dd_pos p hp).ne'
    have hdelta : (actualNoise p t x-p.b*t)/(cc p+uu p)=phaseReal p x.1 t-phaseReal p x.1 0 := by
      apply (div_eq_iff hd).2
      simp only [actualNoise,planeContinuous_eq_of_admissible hx]
      simp only [sub_zero] at hh
      linarith only [hh]
    rw [hdelta]
    unfold phaseReal
    ring
  · exact hGx

theorem forget_generated {e : PlaneRay} (he : e.generated) : e.forget.generated := by
  intro T
  have h := he T
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro s hs
  obtain ⟨_,htip,hc,hstep⟩ := h.2.2.2 s hs
  exact ⟨⟨le_rfl,by unfold fullTurn;positivity⟩,htip,hc,hstep⟩

theorem measurable_forget : Measurable PlaneRay.forget := by
  apply measurable_comap_iff.2
  have h := measurable_planeTuple
  have hη : Measurable (fun e : PlaneRay=>e.η) := measurable_planeη
  have hc : Measurable (fun e : PlaneRay=>decide (Continuous e.U ∧ Continuous e.η)) :=
    (measurable_fst.comp measurable_snd.snd.snd).comp h
  change Measurable (fun e : PlaneRay=>(e.U,(fun _ : ℝ=>(0:ℝ)),e.η,decide (Continuous e.U ∧ Continuous e.η),decide (Continuous (fun _ : ℝ=>(0:ℝ)))))
  exact measurable_planeU.prodMk (measurable_const.prodMk (hη.prodMk (hc.prodMk measurable_const)))

/-- The ray image is determined by the law of its angular coordinates
whenever generation and continuity hold on the parameter space. -/
theorem map_ray_eq_of_angle_law {Ω : Type} [MeasurableSpace Ω]
    {P Q : Measure Ω} {R : Ω→PlaneRay} (hR : Measurable R)
    (hP : ∀ᵐ x∂P,(R x).generated ∧ Continuous (R x).X)
    (hQ : ∀ᵐ x∂Q,(R x).generated ∧ Continuous (R x).X)
    (hA : P.map (fun x=>((R x).U,(R x).X))=Q.map (fun x=>((R x).U,(R x).X))) :
    P.map R=Q.map R := by
  let T (a : PlaneRay) := (a.U,a.X,a.η,decide (Continuous a.U ∧ Continuous a.η),decide (Continuous a.X))
  let A (x : Ω) := ((R x).U,(R x).X)
  let G (p : (ℝ→ℝ)×(ℝ→ℝ)) := (p.1,p.2,exteriorTipM p.1,true,true)
  have hT : Measurable T := measurable_planeTuple
  have hAm : Measurable A := (measurable_planeU.prodMk measurable_planeX).comp hR
  have hGm : Measurable G := measurable_fst.prodMk (measurable_snd.prodMk
    ((Measurable.of_eval fun t=>(measurable_exteriorTipM t).comp measurable_fst).prodMk measurable_const))
  have he (M : Measure Ω) (hM : ∀ᵐ x∂M,(R x).generated ∧ Continuous (R x).X) :
      T ∘ R=ᵐ[M] G ∘ A := by
    filter_upwards [hM] with x hx
    have hc := N20_0.continuous_of_generated hx.1
    simp [T,G,A,Function.comp_apply,exteriorTipM_eq_generated hx.1,hc.1,hc.2,hx.2]
  have hEq : P.map (T∘R)=Q.map (T∘R) := by
    rw [Measure.map_congr (he P hP),Measure.map_congr (he Q hQ),← Measure.map_map hGm hAm,
      ← Measure.map_map hGm hAm,hA]
  ext U hU
  obtain ⟨V,hV,rfl⟩ : ∃ V, MeasurableSet V ∧ T ⁻¹' V=U := hU
  rw [Measure.map_apply hR (hT hV),Measure.map_apply hR (hT hV)]
  change P ((T∘R)⁻¹' V)=Q ((T∘R)⁻¹' V)
  rw [← Measure.map_apply (hT.comp hR) hV,← Measure.map_apply (hT.comp hR) hV,hEq]

theorem actual_ray_law_eq {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K) :
    (p.ρ≠0 → J.map Prod.fst=K.map Prod.fst) ∧
      J.map (fun x=>x.1.forget)=K.map (fun x=>x.1.forget) := by
  let R (x : PlanePair p) := (toBilateralPath (actualNoise p) (continuous_actualNoise p) x,phaseCircle p 0 x)
  have hR : Measurable R := (measurable_toBilateralPath (measurable_actualNoise p) (continuous_actualNoise p)).prodMk
    (measurable_phaseCircle p 0)
  have hA := measurable_angleRead p hp
  have hmap := congrArg (Measure.map (angleRead p)) (phase_noise_law_eq hp hJ hK)
  rw [Measure.map_map hA hR,Measure.map_map hA hR] at hmap
  simp only [Function.comp_def,R] at hmap
  rw [Measure.map_congr (ae_angleRead_actual hp hJ),Measure.map_congr (ae_angleRead_actual hp hK)] at hmap
  have hU : J.map (fun x=>x.1.U)=K.map (fun x=>x.1.U) := by
    have h := congrArg (Measure.map Prod.fst) hmap
    have hA' : Measurable (fun x : PlanePair p=>(x.1.U,if p.ρ=0 then fun _=>0 else x.1.X)) := by
      apply Measurable.prodMk (N20_0.measurable_planeU.comp measurable_fst)
      split_ifs
      · exact measurable_const
      · exact N20_0.measurable_planeX.comp measurable_fst
    rw [Measure.map_map measurable_fst hA',Measure.map_map measurable_fst hA'] at h
    exact h
  constructor
  · intro hr
    apply map_ray_eq_of_angle_law measurable_fst
    · exact hJ.2.2.1.mono fun _ h=>⟨fun T=>(h.2 T).1,continuous_X_of_admissible h⟩
    · exact hK.2.2.1.mono fun _ h=>⟨fun T=>(h.2 T).1,continuous_X_of_admissible h⟩
    simpa [if_neg hr,Function.comp_def] using hmap
  · apply map_ray_eq_of_angle_law (measurable_forget.comp measurable_fst)
    · exact hJ.2.2.1.mono fun _ h=>⟨forget_generated (fun T=>(h.2 T).1),continuous_const⟩
    · exact hK.2.2.1.mono fun _ h=>⟨forget_generated (fun T=>(h.2 T).1),continuous_const⟩
    change J.map (fun x=>(x.1.U,fun _ : ℝ=> (0:ℝ)))=K.map (fun x=>(x.1.U,fun _ : ℝ=> (0:ℝ)))
    have h := congrArg (Measure.map (fun u : ℝ→ℝ=>(u,fun _ : ℝ=>(0:ℝ)))) hU
    have huM : Measurable (fun x : PlanePair p=>x.1.U) := N20_0.measurable_planeU.comp measurable_fst
    have hm : Measurable (fun u : ℝ→ℝ=>(u,fun _ : ℝ=>(0:ℝ))) := measurable_id.prodMk measurable_const
    rw [Measure.map_map hm huM,Measure.map_map hm huM] at h
    exact h

end IGBlueprint.Lib.N21_3
