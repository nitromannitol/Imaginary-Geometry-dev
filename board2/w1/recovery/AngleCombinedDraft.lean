import IGBlueprint.Lib.N21_3PhaseUniform
import IGBlueprint.Lib.N20_0GapStationary
import Mathlib.Probability.Process.FiniteDimensionalLaws
import IGBlueprint.Lib.N21_3GapPullback
import IGBlueprint.Lib.N20_0TraceRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0

local instance : Fact (0<fullTurn) := ⟨by unfold fullTurn;positivity⟩

/-- The same bilateral Brownian path and the angle at time zero determine
the finite-dimensional distributions of every prescribed ray. -/
theorem phase_noise_law_eq {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K) :
    J.map (fun x=>(toBilateralPath (actualNoise p) (continuous_actualNoise p) x,phaseCircle p 0 x)) =
      K.map (fun x=>(toBilateralPath (actualNoise p) (continuous_actualNoise p) x,phaseCircle p 0 x)) := by
  haveI := hJ.1
  haveI := hK.1
  let A (x : PlanePair p) (t : ℝ) := (actualNoise p t x,phaseCircle p 0 x)
  have hA : Measurable A := Measurable.of_eval fun t=>(measurable_actualNoise p t).prodMk (measurable_phaseCircle p 0)
  have hfinite (I : Finset ℝ) : J.map (fun x=>I.restrict (A x))=K.map (fun x=>I.restrict (A x)) := by
    obtain ⟨b,hb⟩ := I.finite_toSet.bddBelow
    let s := min b 0
    have hs : s≤0 := min_le_right _ _
    have hst (t : I) : s≤(t:ℝ) := (min_le_left _ _).trans (hb t.2)
    let H (x : PlanePair p) (t : ℝ≥0) := actualNoise p (s+t) x-actualNoise p s x
    have hH : Measurable H := Measurable.of_eval fun t=>(measurable_actualNoise p _).sub (measurable_actualNoise p _)
    let R (z : AddCircle fullTurn × (ℝ≥0→ℝ)) (t : I) :=
      (z.2 ((t:ℝ)-s).toNNReal-z.2 (-s).toNNReal,
        z.1+(((z.2 (-s).toNNReal-p.b*(-s))/(cc p+uu p):ℝ):AddCircle fullTurn))
    have hR : Measurable R := by
      apply Measurable.of_eval
      intro t
      have h1 := (measurable_pi_apply ((t:ℝ)-s).toNNReal).comp
        (measurable_snd : Measurable (Prod.snd : AddCircle fullTurn × (ℝ≥0→ℝ)→_))
      have h2 := (measurable_pi_apply (-s).toNNReal).comp
        (measurable_snd : Measurable (Prod.snd : AddCircle fullTurn × (ℝ≥0→ℝ)→_))
      exact (h1.sub h2).prodMk (measurable_fst.add (AddCircle.measurable_mk'.comp
        ((h2.sub_const _).div_const _)))
    have hread (M : Measure (PlanePair p)) (hM : PlanePrescription p M) :
        M.map (fun x=>I.restrict (A x))=(circleAngleLaw.prod (M.map H)).map R := by
      haveI := hM.1
      have he : (fun x=>I.restrict (A x))=ᵐ[M] R ∘ (fun x=>(phaseCircle p s x,H x)) := by
        filter_upwards [ae_phaseCircle_increment hp hM s 0] with x hx
        funext t
        apply Prod.ext
        · simp only [A,R,H,Function.comp_apply,Finset.restrict]
          rw [Real.coe_toNNReal _ (sub_nonneg.2 (hst t)),Real.coe_toNNReal _ (neg_nonneg.2 hs),
            show s+((t:ℝ)-s)=(t:ℝ) by ring,show s + -s=0 by ring,actualNoise_zero]
          ring
        · simp only [A,R,H,Function.comp_apply,Finset.restrict]
          rw [Real.coe_toNNReal _ (neg_nonneg.2 hs),show s + -s=0 by ring]
          simpa only [zero_sub,actualNoise_zero] using hx
      rw [Measure.map_congr he,← Measure.map_map hR ((measurable_phaseCircle p s).prodMk hH)]
      rw [(phaseCircle_indep_future hp hM s).map_prod_eq_prod_map_map
        (measurable_phaseCircle p s).aemeasurable hH.aemeasurable,phaseCircle_uniform hp hM s]
    have hnoise : J.map H=K.map H := by
      have hJb := (actualNoise_cut hp hJ s).1.toIsPreBrownianReal
      have hKb := (actualNoise_cut hp hK s).1.toIsPreBrownianReal
      have hfinite' (I : Finset ℝ≥0) : J.map (fun x=>I.restrict (H x))=K.map (fun x=>I.restrict (H x)) :=
        (hJb.hasLaw I).map_eq.trans (hKb.hasLaw I).map_eq.symm
      have h1 := ProbabilityTheory.isProjectiveLimit_map (P:=J) (X:=fun t x=>H x t) hH.aemeasurable
      have h2 := ProbabilityTheory.isProjectiveLimit_map (P:=K) (X:=fun t x=>H x t) hH.aemeasurable
      simp_rw [hfinite'] at h1
      exact h1.unique h2
    rw [hread J hJ,hread K hK,hnoise]
  have hLimJ := ProbabilityTheory.isProjectiveLimit_map (P:=J) (X:=fun t x=>A x t) hA.aemeasurable
  have hLimK := ProbabilityTheory.isProjectiveLimit_map (P:=K) (X:=fun t x=>A x t) hA.aemeasurable
  simp_rw [hfinite] at hLimJ
  have heq : J.map A=K.map A := hLimJ.unique hLimK
  let r (z : ℝ→ℝ×AddCircle fullTurn) := (fun t=>(z t).1,(z 0).2)
  have hr : Measurable r := (Measurable.of_eval fun t=>(measurable_pi_apply t).fst).prodMk
    (measurable_pi_apply 0).snd
  have hraw := congrArg (Measure.map r) heq
  rw [Measure.map_map hr hA,Measure.map_map hr hA] at hraw
  let T (x : PlanePair p) := (toBilateralPath (actualNoise p) (continuous_actualNoise p) x,phaseCircle p 0 x)
  let S (z : BilateralPath × AddCircle fullTurn) := (z.1.1,z.2)
  have hT : Measurable T := (measurable_toBilateralPath (measurable_actualNoise p) (continuous_actualNoise p)).prodMk
    (measurable_phaseCircle p 0)
  have hS : Measurable S := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hSgen : MeasurableSpace.comap S (inferInstance : MeasurableSpace ((ℝ→ℝ) × AddCircle fullTurn))=(inferInstance : MeasurableSpace (BilateralPath × AddCircle fullTurn)) := by
    change MeasurableSpace.comap (Prod.map (Subtype.val : BilateralPath→(ℝ→ℝ)) (id : AddCircle fullTurn→AddCircle fullTurn)) _=_
    rw [Prod.instMeasurableSpace,MeasurableSpace.comap_prodMap,MeasurableSpace.comap_id]
    rfl
  ext U hU
  have hU' : MeasurableSet[MeasurableSpace.comap S inferInstance] U := by rw [hSgen];exact hU
  obtain ⟨V,hV,rfl⟩ := hU'
  rw [← Measure.map_apply hS hV,← Measure.map_apply hS hV,
    Measure.map_map hS hT,Measure.map_map hS hT]
  change J.map (r∘A) V=K.map (r∘A) V
  rw [hraw]

end IGBlueprint.Lib.N21_3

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