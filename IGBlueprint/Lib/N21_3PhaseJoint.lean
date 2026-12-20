import IGBlueprint.Lib.N21_3PhaseUniform
import IGBlueprint.Lib.N20_0GapStationary
import Mathlib.Probability.Process.FiniteDimensionalLaws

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
