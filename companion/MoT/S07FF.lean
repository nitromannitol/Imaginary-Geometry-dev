import MoT.S07FC
import MoT.S07FD
import MoT.S07FE

/-! # S07F, file F: pairs of the stationary gap are exchangeable; the gap is reversible -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0
open scoped NNReal Real ENNReal BoundedContinuousFunction

namespace MoT.S07F

variable {k w : ℝ}

theorem lam_ne (hk : 0 < k) (hw : 0 < w) {i j : ℕ} (h : i ≠ j) : lam k w i ≠ lam k w j :=
  fun e => h ((lam_strictMono hk hw).injective e)

/-- The mean of an eigenvector under the kernel. -/
theorem integral_obs_gapKer (hk : 0 < k) (hw : 0 < w) {p : Polynomial ℝ} {l : ℝ} (hp : gen k w p = -l • p) {x : ℝ}
    (hx : x ∈ Icc 0 (2 * π)) (d : ℝ≥0) : ∫ y, obs p (y d) ∂gapKer hk hw x = Real.exp (-l * d) * obs p x := by
  have hm : AEStronglyMeasurable (fun y : ℝ≥0 → ℝ => obs p (y d)) (wien.map (gapFrom k w x)) :=
    ((continuous_obs p).measurable.comp (measurable_pi_apply d)).aestronglyMeasurable
  have e (z : ℝ) : obs p (2 * π - z) = tst p z := (tst_eq p z).symm
  have h := integral_tst_gapPath hk hw wien_bm hp (x := 2 * π - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ d
  rw [gapKer_apply, integral_map (measurable_gapFrom hk hw x).aemeasurable hm]
  simp only [gapFrom, e]
  rw [h, ← e, sub_sub_cancel]

/-- Two times and two eigenvectors. -/
theorem integral_eig (hk : 0 < k) (hw : 0 < w) (p : Polynomial ℝ) {q : Polynomial ℝ} {l : ℝ} (hq : gen k w q = -l • q)
    (s : ℝ) (d : ℝ≥0) : ∫ a, obs p (a.X s) * obs q (a.X (s + d)) ∂wpLaw k (w - 2) 0 =
      Real.exp (-l * d) * ∫ x, obs p x * obs q x ∂gapLaw k (w - 2) 0 := by
  have := (planeLaw hk hw).1
  have hm1 : Measurable (fun a : PlaneRay => stopAt s a.X) := (measurable_stopAt s).comp measurable_planeX
  have hm2 : Measurable (fun a : PlaneRay => startAt s a.X) := (measurable_startAt s).comp measurable_planeX
  have hX (t : ℝ) : Measurable (fun a : PlaneRay => a.X t) := (measurable_pi_apply t).comp measurable_planeX
  have hop := (continuous_obs p).measurable
  have hoq := (continuous_obs q).measurable
  obtain ⟨C, hC0, hC⟩ := obs_bdd p
  obtain ⟨C', -, hC'⟩ := obs_bdd q
  let f (z : (ℝ → ℝ) × (ℝ≥0 → ℝ)) := obs p (z.1 s) * obs q (z.2 d)
  have hf : Measurable f := (hop.comp ((measurable_pi_apply s).comp measurable_fst)).mul
    (hoq.comp ((measurable_pi_apply d).comp measurable_snd))
  have hfb (z) : ‖f z‖ ≤ C * C' := by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hC _) (hC' _) (abs_nonneg _) hC0
  have h := congrArg (fun m => ∫ z, f z ∂m) (joint_law hk hw s)
  have : IsProbabilityMeasure ((wpLaw k (w - 2) 0).map (fun a => stopAt s a.X)) :=
    (Measure.isProbabilityMeasure_map_iff hm1.aemeasurable).2 inferInstance
  beta_reduce at h
  rw [integral_map (hm1.prodMk hm2).aemeasurable hf.aestronglyMeasurable,
    Measure.integral_compProd (Integrable.of_bound hf.aestronglyMeasurable (C * C') (ae_of_all _ hfb))] at h
  have h2 : ∀ x, ∫ y, f (x, y) ∂((gapKer hk hw).comap (fun x => x s) (measurable_pi_apply s)) x =
      obs p (x s) * ∫ y, obs q (y d) ∂gapKer hk hw (x s) := fun x => by
    simp only [f, Kernel.comap_apply]; rw [integral_const_mul]
  simp_rw [h2] at h
  have hKm : Measurable (fun x : ℝ → ℝ => obs p (x s) * ∫ y, obs q (y d) ∂gapKer hk hw (x s)) :=
    (hop.comp (measurable_pi_apply s)).mul (((hoq.comp (measurable_pi_apply d)).stronglyMeasurable.integral_kernel
      (κ := gapKer hk hw)).measurable.comp (measurable_pi_apply s))
  rw [integral_map hm1.aemeasurable hKm.aestronglyMeasurable] at h
  have h3 : ∫ a, obs p (a.X s) * obs q (a.X (s + d)) ∂wpLaw k (w - 2) 0 =
      ∫ a, Real.exp (-l * d) * (obs p (a.X s) * obs q (a.X s)) ∂wpLaw k (w - 2) 0 := by
    refine Eq.trans ?_ (h.trans (integral_congr_ae ?_))
    · simp [f, stopAt, startAt]
    · filter_upwards [ae_gap_mem hk hw] with a ha
      simp only [stopAt, min_self]
      rw [integral_obs_gapKer hk hw hq (ha.2 s)]
      ring
  have h4 := integral_map (μ := wpLaw k (w - 2) 0) (hX s).aemeasurable (f := fun x => obs p x * obs q x)
    (hop.mul hoq).aestronglyMeasurable
  rw [h3, integral_const_mul, ← map_eval hk hw s, h4]

/-- Exchangeability on polynomials. -/
theorem exchange_obs (hk : 0 < k) (hw : 0 < w) (s : ℝ) (d : ℝ≥0) (p q : Polynomial ℝ) :
    ∫ a, obs p (a.X s) * obs q (a.X (s + d)) ∂wpLaw k (w - 2) 0 = ∫ a, obs p (a.X (s + d)) * obs q (a.X s) ∂wpLaw k (w - 2) 0 := by
  have := (planeLaw hk hw).1
  have hX (t : ℝ) : Measurable (fun a : PlaneRay => a.X t) := (measurable_pi_apply t).comp measurable_planeX
  have hI (p q : Polynomial ℝ) (t u : ℝ) : Integrable (fun a : PlaneRay => obs p (a.X t) * obs q (a.X u)) (wpLaw k (w - 2) 0) := by
    obtain ⟨C, hC0, hC⟩ := obs_bdd p
    obtain ⟨C', -, hC'⟩ := obs_bdd q
    refine Integrable.of_bound (((continuous_obs p).measurable.comp (hX t)).mul
      ((continuous_obs q).measurable.comp (hX u))).aestronglyMeasurable (C * C') (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hC _) (hC' _) (abs_nonneg _) hC0
  have oadd (p q : Polynomial ℝ) (x : ℝ) : obs (p + q) x = obs p x + obs q x := by simp [obs]
  have osmul (c : ℝ) (p : Polynomial ℝ) (x : ℝ) : obs (c • p) x = c * obs p x := by simp [obs]
  have ozero (x : ℝ) : obs 0 x = 0 := by simp [obs]
  induction mem_span_eig hk hw p using Submodule.span_induction with
  | zero => simp [ozero]
  | add p p' _ _ h h' => simp_rw [oadd, add_mul]; rw [integral_add (hI _ _ _ _) (hI _ _ _ _), integral_add (hI _ _ _ _) (hI _ _ _ _), h, h']
  | smul c p _ h => simp_rw [osmul, mul_assoc]; rw [integral_const_mul, integral_const_mul, h]
  | mem p hp =>
    induction mem_span_eig hk hw q using Submodule.span_induction with
    | zero => simp [ozero]
    | add q q' _ _ h h' => simp_rw [oadd, mul_add]; rw [integral_add (hI _ _ _ _) (hI _ _ _ _), integral_add (hI _ _ _ _) (hI _ _ _ _), h, h']
    | smul c q _ h => simp_rw [osmul, mul_left_comm _ c]; rw [integral_const_mul, integral_const_mul, h]
    | mem q hq =>
      obtain ⟨i, hi⟩ := hp
      obtain ⟨j, hj⟩ := hq
      rw [integral_eig hk hw p hj]
      simp_rw [mul_comm (obs p (PlaneRay.X _ (s + d)))]
      rw [integral_eig hk hw q hi]
      simp_rw [mul_comm (obs q _)]
      by_cases h : i = j
      · rw [h]
      · rw [orthogonal hk hw hi hj (lam_ne hk hw h), mul_zero, mul_zero]

/-- **Pairs of the stationary gap are exchangeable.** -/
theorem exchange (hk : 0 < k) (hw : 0 < w) (s : ℝ) (d : ℝ≥0) :
    (wpLaw k (w - 2) 0).map (fun a => (a.X s, a.X (s + d))) = (wpLaw k (w - 2) 0).map (fun a => (a.X (s + d), a.X s)) := by
  have := (planeLaw hk hw).1
  have hX (t : ℝ) : Measurable (fun a : PlaneRay => a.X t) := (measurable_pi_apply t).comp measurable_planeX
  have hI (t : ℝ) : ∀ᵐ a ∂wpLaw k (w - 2) 0, a.X t ∈ Icc 0 (2 * π) := (ae_gap_mem hk hw).mono fun a h => h.2 t
  have hp1 : IsProbabilityMeasure ((wpLaw k (w - 2) 0).map (fun a => (a.X s, a.X (s + d)))) :=
    (Measure.isProbabilityMeasure_map_iff ((hX s).prodMk (hX (s + d))).aemeasurable).2 inferInstance
  have hp2 : IsProbabilityMeasure ((wpLaw k (w - 2) 0).map (fun a => (a.X (s + d), a.X s))) :=
    (Measure.isProbabilityMeasure_map_iff ((hX (s + d)).prodMk (hX s)).aemeasurable).2 inferInstance
  refine Measure.ext_of_integral_mul_boundedContinuousFunction fun f g => ?_
  have hm : Measurable (fun z : ℝ × ℝ => f z.1 * g z.2) :=
    (f.continuous.measurable.comp measurable_fst).mul (g.continuous.measurable.comp measurable_snd)
  rw [integral_map ((hX s).prodMk (hX (s + d))).aemeasurable hm.aestronglyMeasurable,
    integral_map ((hX (s + d)).prodMk (hX s)).aemeasurable hm.aestronglyMeasurable]
  have hfb (y : ℝ) : |f y| ≤ ‖f‖ := f.norm_coe_le_norm y
  have hgb (y : ℝ) : |g y| ≤ ‖g‖ := g.norm_coe_le_norm y
  -- first replace the test at the later time
  have step1 (p : Polynomial ℝ) : ∫ a, g (a.X (s + d)) * obs p (a.X s) ∂wpLaw k (w - 2) 0 =
      ∫ a, g (a.X s) * obs p (a.X (s + d)) ∂wpLaw k (w - 2) 0 := by
    obtain ⟨C, -, hC⟩ := obs_bdd p
    have h := dens (P := wpLaw k (w - 2) 0) (h1 := fun a => obs p (a.X s)) (h2 := fun a => obs p (a.X (s + d)))
      (Z1 := fun a => a.X (s + d)) (Z2 := fun a => a.X s) ((continuous_obs p).measurable.comp (hX _))
      ((continuous_obs p).measurable.comp (hX _)) (hX _) (hX _) (fun a => hC _) (fun a => hC _) (hI _) (hI _)
      (fun q => exchange_obs hk hw s d p q) g.continuous hgb
    simp_rw [mul_comm (g _)]
    exact h
  have h := dens (P := wpLaw k (w - 2) 0) (h1 := fun a => g (a.X (s + d))) (h2 := fun a => g (a.X s))
      (Z1 := fun a => a.X s) (Z2 := fun a => a.X (s + d)) (g.continuous.measurable.comp (hX _))
      (g.continuous.measurable.comp (hX _)) (hX _) (hX _) (fun a => hgb _) (fun a => hgb _) (hI _) (hI _)
      step1 f.continuous hfb
  simp_rw [mul_comm (f _)]
  exact h

/-- **(a) The stationary gap is reversible.** -/
theorem reversible (hk : 0 < k) (hw : 0 < w) :
    (wpLaw k (w - 2) 0).map (fun a t => a.X (-t)) = (wpLaw k (w - 2) 0).map PlaneRay.X := by
  have := (planeLaw hk hw).1
  exact map_neg_eq (K := gapKer hk hw) measurable_planeX (fun s t => (map_eval hk hw s).trans (map_eval hk hw t).symm)
    (markov hk hw) (exchange hk hw)

end MoT.S07F
