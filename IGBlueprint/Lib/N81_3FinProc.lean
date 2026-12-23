import IGBlueprint.Lib.N73_1FinLift
import IGBlueprint.Lib.N81_3FinRec

/-! # Node 81.3: the two sided circle Brownian motion

`pr v m₀ m₁` is a process with continuous paths on the sample space: a uniform angle, a two sided noise of rate `v` and the drifts `m₀`, `m₁` on the two sides.
`pr_law`: at each time the phase is uniform and independent of the whole noise. `circleBrownian_pr`: its law is a circle Brownian motion in the corrected sense. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 QuantumZipper.RS

variable {v m₀ m₁ : ℝ}

/-- The noise with drift. -/
def nz (v m₀ m₁ : ℝ) (w : CPath × CPath) (t : ℝ) : ℝ := Real.sqrt v * bilateralNoise t w + (m₀ * min t 0 + m₁ * max t 0)

/-- The two sided process. -/
def pr (v m₀ m₁ : ℝ) (x : EntranceSample) (t : ℝ) : ℝ := phaseAngle x.2 + nz v m₀ m₁ x.1 t

theorem nz_continuous (w : CPath × CPath) : Continuous (nz v m₀ m₁ w) := by
  have := continuous_bilateralNoise w
  unfold nz; fun_prop

theorem pr_continuous (x : EntranceSample) : Continuous (pr v m₀ m₁ x) := continuous_const.add (nz_continuous _)

theorem nz_measurable (t : ℝ) : Measurable fun w => nz v m₀ m₁ w t := ((measurable_bilateralNoise t).const_mul _).add_const _

theorem pr_measurable : Measurable (pr v m₀ m₁) :=
  Measurable.of_eval fun t => (measurable_phaseAngle.comp measurable_snd).add ((nz_measurable t).comp measurable_fst)

theorem pr_sub (x : EntranceSample) (s t : ℝ) : pr v m₀ m₁ x s - pr v m₀ m₁ x t = nz v m₀ m₁ x.1 s - nz v m₀ m₁ x.1 t := by
  unfold pr; ring

theorem nz_sub (w : CPath × CPath) (s t : ℝ) : nz v m₀ m₁ w t - nz v m₀ m₁ w s =
    Real.sqrt v * (bilateralNoise t w - bilateralNoise s w) + driftAcross m₀ m₁ s t := by
  unfold nz driftAcross; ring

theorem uniform_prob : IsProbabilityMeasure uniformPhase := by
  rw [← circleAngleLaw_map_phase]
  exact (Measure.isProbabilityMeasure_map_iff measurable_circlePhase.aemeasurable).2 inferInstance

instance : IsProbabilityMeasure uniformPhase := uniform_prob

/-- **A phase shifted by a function of the noise is uniform and independent of the noise.** -/
theorem phase_law {c : CPath × CPath → ℝ} (hc : Measurable c) :
    Q0.map (fun x => (x.1, cis (phaseAngle x.2 + c x.1))) = (W0.prod W0).prod uniformPhase := by
  have hc' : Measurable fun w => (c w : AddCircle fullTurn) := AddCircle.measurable_mk'.comp hc
  have h := map_addCircle_random_shift (P := W0.prod W0) hc'
  have he : (fun x : EntranceSample => (x.1, cis (phaseAngle x.2 + c x.1))) =
      (Prod.map id N20_0.circlePhase) ∘ fun p : (CPath × CPath) × AddCircle fullTurn => (p.1, p.2 + (c p.1 : AddCircle fullTurn)) := by
    funext x
    refine Prod.ext rfl ?_
    show _ = N20_0.circlePhase (x.2 + (c x.1 : AddCircle fullTurn))
    rw [← phaseAngle_coe x.2, ← AddCircle.coe_add, circlePhase_coe, phaseAngle_coe]
  have hm : Measurable fun p : (CPath × CPath) × AddCircle fullTurn => (p.1, p.2 + (c p.1 : AddCircle fullTurn)) :=
    measurable_fst.prodMk (measurable_snd.add (hc'.comp measurable_fst))
  rw [he, ← Measure.map_map (measurable_id.prodMap measurable_circlePhase) hm]
  unfold Q0
  rw [h, ← Measure.map_prod_map _ _ measurable_id measurable_circlePhase, Measure.map_id, circleAngleLaw_map_phase]

theorem pr_law (t : ℝ) : Q0.map (fun x => (x.1, cis (pr v m₀ m₁ x t))) = (W0.prod W0).prod uniformPhase :=
  phase_law (nz_measurable t)

theorem pr_phase (t : ℝ) : Q0.map (fun x => cis (pr v m₀ m₁ x t)) = uniformPhase := by
  have h := congrArg (fun P => P.map Prod.snd) (pr_law (v := v) (m₀ := m₀) (m₁ := m₁) t)
  have hm : Measurable fun x => (x.1, cis (pr v m₀ m₁ x t)) :=
    measurable_fst.prodMk (N73_1Fin.measurable_cis.comp ((measurable_pi_apply t).comp pr_measurable))
  simp only [Measure.map_map measurable_snd hm, Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

/-- The increments of the noise over consecutive intervals are independent and normal. -/
theorem noise_inc (n : ℕ) (t : ℕ → ℝ) (ht : StrictMono t) :
    iIndepFun (fun (i : Fin n) w => bilateralNoise (t (i.val+1)) w - bilateralNoise (t i.val) w) (W0.prod W0) ∧
      ∀ i : ℕ, (W0.prod W0).map (fun w => bilateralNoise (t (i+1)) w - bilateralNoise (t i) w) = gaussianReal 0 (t (i+1) - t i).toNNReal := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-(t 0))
  have hpos : ∀ i, 0 ≤ t i + N := fun i => by have := ht.monotone (Nat.zero_le i); linarith
  let u : ℕ → ℝ≥0 := fun i => (t i + N).toNNReal
  have hu : ∀ i, (u i : ℝ) = t i + N := fun i => Real.coe_toNNReal _ (hpos i)
  have hB := brownInc N
  have he : ∀ i j : ℕ, ∀ w, entranceIncrement bilateralNoise N (u j) w - entranceIncrement bilateralNoise N (u i) w =
      bilateralNoise (t j) w - bilateralNoise (t i) w := fun i j w => by
    have h1 : ∀ k, -(N : ℝ) + u k = t k := fun k => by rw [hu]; ring
    simp only [entranceIncrement, h1]; ring
  refine ⟨?_, fun i => ?_⟩
  · have h := hB.hasIndepIncrements n (fun i => u i.val) (fun i j hij => Real.toNNReal_le_toNNReal (by
      have := ht.monotone (show i.val ≤ j.val from hij); linarith))
    exact h.congr fun i => ae_of_all _ fun w => he _ _ w
  · have h := hB.hasLaw_sub (u (i+1)) (u i)
    have h2 : (W0.prod W0).map (fun w => bilateralNoise (t (i+1)) w - bilateralNoise (t i) w) =
        (W0.prod W0).map (entranceIncrement bilateralNoise N (u (i+1)) - entranceIncrement bilateralNoise N (u i)) :=
      congrArg (fun F => (W0.prod W0).map F) (funext fun w => (he i (i+1) w).symm)
    rw [h2, h.map_eq]
    congr 1
    apply NNReal.eq
    have := ht (Nat.lt_succ_self i)
    rw [Real.coe_toNNReal _ (by linarith)]
    show dist (u (i+1) : ℝ) (u i : ℝ) = _
    rw [hu, hu, Real.dist_eq, abs_of_nonneg (by linarith)]; ring

theorem normalAt_gaussian (m : ℝ) (v : ℝ≥0) : NormalAt (gaussianReal m v) m v := by
  refine ⟨inferInstance, v.2, fun t => ?_⟩
  have h := charFun_gaussianReal (μ := m) (v := v) t
  rw [charFun_apply_real] at h
  unfold cis charGaussian
  push_cast at h ⊢
  rw [h]
  congr 1
  ring

theorem sqrt_sq_nn (hv : 0 < v) (s : ℝ) (hs : 0 ≤ s) : (NNReal.mk (Real.sqrt v ^ 2) (sq_nonneg _) * s.toNNReal : ℝ≥0) = (v*s).toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (by positivity)]
  show Real.sqrt v ^ 2 * s = v * s
  rw [Real.sq_sqrt hv.le]

/-- The law of one increment of the process. -/
theorem nz_inc_law (hv : 0 < v) (t : ℕ → ℝ) (ht : StrictMono t) (i : ℕ) :
    (W0.prod W0).map (fun w => nz v m₀ m₁ w (t (i+1)) - nz v m₀ m₁ w (t i)) =
      gaussianReal (driftAcross m₀ m₁ (t i) (t (i+1))) (v * (t (i+1) - t i)).toNNReal := by
  have h := (noise_inc 0 t ht).2 i
  have hm : Measurable fun w => bilateralNoise (t (i+1)) w - bilateralNoise (t i) w :=
    (measurable_bilateralNoise _).sub (measurable_bilateralNoise _)
  have he : (fun w => nz v m₀ m₁ w (t (i+1)) - nz v m₀ m₁ w (t i)) =
      (fun y => y + driftAcross m₀ m₁ (t i) (t (i+1))) ∘ (fun y => Real.sqrt v * y) ∘
        fun w => bilateralNoise (t (i+1)) w - bilateralNoise (t i) w := funext fun w => nz_sub w _ _
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) hm, h, gaussianReal_map_const_mul,
    gaussianReal_map_add_const, mul_zero, zero_add]
  congr 1
  exact sqrt_sq_nn hv _ (by have := ht (Nat.lt_succ_self i); simp only [Nat.succ_eq_add_one] at this; linarith)

/-- **The law of the process is a circle Brownian motion** in the corrected sense. -/
theorem circleBrownian_pr (hv : 0 < v) : CircleBrownian' v m₀ m₁ (Q0.map (pr v m₀ m₁)) := by
  have hprob : IsProbabilityMeasure (Q0.map (pr v m₀ m₁)) := (Measure.isProbabilityMeasure_map_iff pr_measurable.aemeasurable).2 inferInstance
  have hcis := N73_1Fin.measurable_cis
  refine ⟨hprob, ⟨⟨EntranceSample, inferInstance, Q0⟩, pr v m₀ m₁, ae_of_all _ pr_continuous, pr_measurable.aemeasurable, rfl⟩, fun t => ?_, ?_⟩
  · have hm : Measurable fun X : ℝ → ℝ => cis (X t) := hcis.comp (measurable_pi_apply t)
    refine ⟨hm.aemeasurable, ?_⟩
    rw [Measure.map_map hm pr_measurable]
    exact pr_phase t
  · intro n t ht Δ
    have hΔ : ∀ i, Measurable (Δ i) := fun i => (measurable_pi_apply _).sub (measurable_pi_apply _)
    let D : Fin n → CPath × CPath → ℝ := fun i w => nz v m₀ m₁ w (t (i.val+1)) - nz v m₀ m₁ w (t i.val)
    have hD : ∀ i, Measurable (D i) := fun i => (nz_measurable _).sub (nz_measurable _)
    have hfst : MeasurePreserving (Prod.fst : EntranceSample → CPath × CPath) Q0 (W0.prod W0) := measurePreserving_fst
    have hcomp : ∀ i, Δ i ∘ pr v m₀ m₁ = D i ∘ Prod.fst := fun i => funext fun x => pr_sub x _ _
    have hlaw : ∀ i, (Q0.map (pr v m₀ m₁)).map (Δ i) = (W0.prod W0).map (D i) := fun i => by
      rw [Measure.map_map (hΔ i) pr_measurable, hcomp, ← Measure.map_map (hD i) measurable_fst, hfst.map_eq]
    have hDi : iIndepFun D (W0.prod W0) := by
      have h := (noise_inc n t ht).1.comp (fun i y => Real.sqrt v * y + driftAcross m₀ m₁ (t i.val) (t (i.val+1))) (fun i => by fun_prop)
      exact h.congr fun i => ae_of_all _ fun w => (nz_sub w _ _).symm
    have hall : (Q0.map (pr v m₀ m₁)).map (fun X i => Δ i X) = (W0.prod W0).map (fun w i => D i w) := by
      rw [Measure.map_map (Measurable.of_eval hΔ) pr_measurable, ← hfst.map_eq, Measure.map_map (Measurable.of_eval hD) measurable_fst]
      exact congrArg (fun F => Q0.map F) (funext fun x => funext fun i => congrFun (hcomp i) x)
    refine ⟨?_, ?_, fun i => ?_⟩
    · rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hΔ i).aemeasurable, hall,
        (iIndepFun_iff_map_fun_eq_pi_map fun i => (hD i).aemeasurable).1 hDi]
      simp only [hlaw]
    · have hm1 : Measurable fun X : ℝ → ℝ => cis (X (t 0)) := hcis.comp (measurable_pi_apply _)
      rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable (Measurable.of_eval hΔ).aemeasurable, hall,
        Measure.map_map hm1 pr_measurable, show (fun X : ℝ → ℝ => cis (X (t 0))) ∘ pr v m₀ m₁ = fun x => cis (pr v m₀ m₁ x (t 0)) from rfl,
        pr_phase, Measure.map_map (hm1.prodMk (Measurable.of_eval hΔ)) pr_measurable]
      have h := pr_law (v := v) (m₀ := m₀) (m₁ := m₁) (t 0)
      have hg : Measurable fun y : (CPath × CPath) × ℂ => (y.2, fun i => D i y.1) :=
        measurable_snd.prodMk ((Measurable.of_eval hD).comp measurable_fst)
      have he : (fun X : ℝ → ℝ => (cis (X (t 0)), fun i => Δ i X)) ∘ pr v m₀ m₁ =
          (fun y : (CPath × CPath) × ℂ => (y.2, fun i => D i y.1)) ∘ fun x => (x.1, cis (pr v m₀ m₁ x (t 0))) :=
        funext fun x => Prod.ext rfl (funext fun i => congrFun (hcomp i) x)
      have hm2 : Measurable fun x : EntranceSample => (x.1, cis (pr v m₀ m₁ x (t 0))) :=
        measurable_fst.prodMk (hcis.comp ((measurable_pi_apply _).comp pr_measurable))
      rw [he, ← Measure.map_map hg hm2, h, show (fun y : (CPath × CPath) × ℂ => (y.2, fun i => D i y.1)) =
        Prod.map id (fun w i => D i w) ∘ Prod.swap from rfl, ← Measure.map_map (measurable_id.prodMap (Measurable.of_eval hD)) measurable_swap,
        Measure.prod_swap, ← Measure.map_prod_map _ _ measurable_id (Measurable.of_eval hD), Measure.map_id]
    · rw [hlaw, show D i = fun w => nz v m₀ m₁ w (t (i.val+1)) - nz v m₀ m₁ w (t i.val) from rfl, nz_inc_law hv t ht]
      have h := normalAt_gaussian (driftAcross m₀ m₁ (t i.val) (t (i.val+1))) (v*(t (i.val+1)-t i.val)).toNNReal
      rwa [Real.coe_toNNReal _ (mul_nonneg hv.le (by have := ht (Nat.lt_succ_self i.val); simp only [Nat.succ_eq_add_one] at this; linarith))] at h

end IGBlueprint.Lib.N81_3Fin
