import MoT.S04B1I

/-!
# B1, part K: `R^{v,d}` near infinity

`∫₀^∞ e^{-λ R_t} dt < ∞` almost surely for every `λ > 0` (`ae_integrableOn_exp_condPos`): `R_t` is at least a third of the sum of the absolute
values of the three coordinates, each has a density at most `(2πvt)^{-1/2}`, so `E e^{-λ R_t} ≤ C t^{-3/2}`. With the bounded level sets of
Lemma 4.1 this gives `R → ∞` (`ae_tendsto_condPos`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B1

variable {v d m : ℝ}

theorem integrable_exp_abs {b : ℝ} (hb : 0 < b) : Integrable fun x : ℝ => Real.exp (-b * |x|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic hb 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    simp only [abs_of_nonpos (show x ≤ 0 from hx)]; ring_nf
  · refine (exp_neg_integrableOn_Ioi 0 hb).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [abs_of_pos (show 0 < x from hx)]

theorem measurePreserving_three : MeasurePreserving (fun b : Fin 3 → HalfPath => (b 0, (b 1, b 2))) (Measure.pi fun _ : Fin 3 => wiener)
    (wiener.prod (wiener.prod wiener)) :=
  ((MeasurePreserving.id wiener).prod (measurePreserving_piFinTwo (fun _ : Fin 2 => wiener))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => wiener) 0)

/-- One coordinate: `E exp(-κ |√v w_t + e|) ≤ (2πt)^{-1/2} ∫ exp(-κ √v |x|) dx`. -/
theorem lintegral_coord_le (hv : 0 < v) (κ e : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (-κ * |√v * (w : HalfPath) t + e|)) ∂wiener ≤
      ENNReal.ofReal (√(2 * Real.pi * t))⁻¹ * ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(κ * √v) * |x|)) := by
  have hsv : 0 < √v := Real.sqrt_pos.2 hv
  have hl := (isPreBrownianReal_coord.hasLaw_eval t).map_eq
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-κ * |√v * x + e|)) := by fun_prop
  have h1 := lintegral_map (μ := wiener) hm (S04L1.measurable_eval t)
  have hl' : wiener.map (fun w : HalfPath => w t) = gaussianReal 0 t := hl
  rw [← h1, hl', gaussianReal_of_var_ne_zero _ ht.ne', lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm]
  have h2 : ∀ x : ℝ, (gaussianPDF 0 t * fun x : ℝ => ENNReal.ofReal (Real.exp (-κ * |√v * x + e|))) x ≤
      ENNReal.ofReal (√(2 * Real.pi * t))⁻¹ * ENNReal.ofReal (Real.exp (-(κ * √v) * |x + e / √v|)) := fun x => by
    simp only [Pi.mul_apply]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (le_of_eq ?_)
    · rw [gaussianPDFReal]
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
      rw [neg_div]; exact neg_nonpos.2 (by positivity)
    · congr 2
      rw [show √v * x + e = √v * (x + e / √v) by field_simp, abs_mul, abs_of_pos hsv]; ring
  refine (lintegral_mono h2).trans (le_of_eq ?_)
  rw [lintegral_const_mul _ (by fun_prop)]
  congr 1
  exact lintegral_add_right_eq_self (μ := volume) (fun x : ℝ => ENNReal.ofReal (Real.exp (-(κ * √v) * |x|))) (e / √v)

theorem exp_condPos_le {l : ℝ} (hl : 0 ≤ l) (hv : 0 < v) (b : Fin 3 → HalfPath) (t : ℝ≥0) :
    Real.exp (-l * condPos v d b t) ≤ Real.exp (-(l / 3) * |√v * b 0 t + d * t|) *
      (Real.exp (-(l / 3) * |√v * b 1 t + 0|) * Real.exp (-(l / 3) * |√v * b 2 t + 0|)) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hs : ∀ x : ℝ, v * x ^ 2 = (√v * x + 0) ^ 2 := fun x => by rw [add_zero, mul_pow, Real.sq_sqrt hv.le]
  have h0 : |√v * b 0 t + d * t| ≤ condPos v d b t := by
    refine Real.abs_le_sqrt ?_; nlinarith [mul_nonneg hv.le (sq_nonneg (b 1 t)), mul_nonneg hv.le (sq_nonneg (b 2 t))]
  have h1 : |√v * b 1 t + 0| ≤ condPos v d b t := by
    refine Real.abs_le_sqrt ?_; rw [← hs]; nlinarith [sq_nonneg (√v * b 0 t + d * t), mul_nonneg hv.le (sq_nonneg (b 2 t))]
  have h2 : |√v * b 2 t + 0| ≤ condPos v d b t := by
    refine Real.abs_le_sqrt ?_; rw [← hs]; nlinarith [sq_nonneg (√v * b 0 t + d * t), mul_nonneg hv.le (sq_nonneg (b 1 t))]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add h0 h1) h2) hl]

theorem ae_integrableOn_exp_condPos (hv : 0 < v) (d : ℝ) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ b ∂Measure.pi fun _ : Fin 3 => wiener, IntegrableOn (fun t : ℝ => Real.exp (-l * condPos v d b t.toNNReal)) (Ici 0) := by
  set K : ℝ≥0∞ := ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(l / 3 * √v) * |x|))
  have hK : K ≠ ∞ := (integrable_exp_abs (b := l / 3 * √v) (by positivity)).lintegral_lt_top.ne
  have hmj : Measurable fun p : (Fin 3 → HalfPath) × ℝ => ENNReal.ofReal (Real.exp (-l * condPos v d p.1 p.2.toNNReal)) :=
    (((measurable_condPos v d).comp (measurable_fst.prodMk measurable_snd.real_toNNReal)).const_mul (-l)).exp.ennreal_ofReal
  -- the bound at a fixed time
  have hbd : ∀ t ∈ Ioi (1 : ℝ), ∫⁻ b, ENNReal.ofReal (Real.exp (-l * condPos v d b t.toNNReal)) ∂Measure.pi (fun _ : Fin 3 => wiener) ≤
      ENNReal.ofReal (t ^ (-(3 / 2) : ℝ)) * (K * (K * K)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := one_pos.trans ht
    set s := t.toNNReal
    have hs : 0 < s := Real.toNNReal_pos.2 ht0
    have hst : (s : ℝ) = t := Real.coe_toNNReal t ht0.le
    set f : ℝ → HalfPath → ℝ≥0∞ := fun e w => ENNReal.ofReal (Real.exp (-(l / 3) * |√v * w s + e|))
    have hf : ∀ e, Measurable (f e) := fun e => by
      have := S04L1.measurable_eval s
      have h : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-(l / 3) * |√v * x + e|)) := by fun_prop
      exact h.comp this
    have h1 : ∫⁻ b, ENNReal.ofReal (Real.exp (-l * condPos v d b s)) ∂Measure.pi (fun _ : Fin 3 => wiener) ≤
        ∫⁻ q : HalfPath × HalfPath × HalfPath, f (d * s) q.1 * (f 0 q.2.1 * f 0 q.2.2) ∂wiener.prod (wiener.prod wiener) := by
      have hq : Measurable fun q : HalfPath × HalfPath × HalfPath => f (d * s) q.1 * (f 0 q.2.1 * f 0 q.2.2) :=
        ((hf _).comp measurable_fst).mul (((hf _).comp measurable_snd.fst).mul ((hf _).comp measurable_snd.snd))
      rw [← measurePreserving_three.lintegral_comp hq]
      refine lintegral_mono fun b => ?_
      simp only [f]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (exp_condPos_le hl.le hv b s)
    refine h1.trans ?_
    have hq : Measurable fun q : HalfPath × HalfPath => f 0 q.1 * f 0 q.2 := ((hf 0).comp measurable_fst).mul ((hf 0).comp measurable_snd)
    rw [lintegral_prod_mul (g := fun q : HalfPath × HalfPath => f 0 q.1 * f 0 q.2) (hf _).aemeasurable hq.aemeasurable,
      lintegral_prod_mul (hf 0).aemeasurable (hf 0).aemeasurable]
    have h2 : ∀ e, ∫⁻ w, f e w ∂wiener ≤ ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) * K := fun e => by
      refine (lintegral_coord_le hv (l / 3) e hs).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      rw [hst, Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
      refine inv_anti₀ (Real.sqrt_pos.2 ht0) (Real.sqrt_le_sqrt ?_)
      nlinarith [Real.pi_gt_three]
    refine (mul_le_mul' (h2 _) (mul_le_mul' (h2 _) (h2 _))).trans (le_of_eq ?_)
    have h3 : ENNReal.ofReal (t ^ (-(3 / 2) : ℝ)) = ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) * (ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (t ^ (-(1 / 2) : ℝ))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht0, ← Real.rpow_add ht0]
      norm_num
    rw [h3]; ring
  have hfin : ∫⁻ b, (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-l * condPos v d b t.toNNReal))) ∂Measure.pi (fun _ : Fin 3 => wiener) ≠ ∞ := by
    rw [lintegral_lintegral_swap hmj.aemeasurable]
    refine ((setLIntegral_mono' measurableSet_Ioi hbd).trans_lt ?_).ne
    rw [lintegral_mul_const _ (by fun_prop)]
    refine ENNReal.mul_lt_top ?_ (ENNReal.mul_lt_top hK.lt_top (ENNReal.mul_lt_top hK.lt_top hK.lt_top))
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) one_pos).lintegral_lt_top
  filter_upwards [ae_lt_top' (Measurable.lintegral_prod_right' (f := fun p : (Fin 3 → HalfPath) × ℝ =>
    ENNReal.ofReal (Real.exp (-l * condPos v d p.1 p.2.toNNReal))) hmj).aemeasurable hfin] with b hb
  have hc : Continuous fun t : ℝ => Real.exp (-l * condPos v d b t.toNNReal) :=
    (continuous_const.mul ((continuous_condPos v d b).comp continuous_real_toNNReal)).rexp
  rw [← Icc_union_Ioi_eq_Ici (zero_le_one (α := ℝ))]
  refine (hc.integrableOn_Icc).union ⟨hc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact hb

/-- A continuous path with bounded sets of visits to large levels and `∫ e^{-R} < ∞` tends to infinity. -/
theorem tendsto_atTop_of_levels {R : ℝ≥0 → ℝ} (hR : Continuous R) (hb : ∀ n : ℕ, BddAbove {t | R t = n + 1})
    (hi : IntegrableOn (fun t : ℝ => Real.exp (-1 * R t.toNNReal)) (Ici 0)) : Tendsto R atTop atTop := by
  refine tendsto_atTop.2 fun C => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge C
  obtain ⟨T, hT⟩ := hb n
  have hne : ∀ t, T < t → R t ≠ n + 1 := fun t ht h => (hT h).not_gt ht
  -- some later value is above the level
  have hex : ∃ t, T < t ∧ (n : ℝ) + 1 < R t := by
    by_contra hc
    push Not at hc
    have h1 : IntegrableOn (fun _ : ℝ => Real.exp (-1 * ((n : ℝ) + 1))) (Ioi (T : ℝ)) := by
      refine Integrable.mono' (hi.mono_set (fun x (hx : (T : ℝ) < x) => T.2.trans hx.le)) aestronglyMeasurable_const ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      have := hc x.toNNReal (Real.lt_toNNReal_iff_coe_lt.2 hx)
      linarith
    rw [integrableOn_const_iff (by simp) ] at h1
    rcases h1 with h1 | h1
    · exact (Real.exp_pos _).ne' (enorm_eq_zero.1 h1)
    · simp at h1
  obtain ⟨t₀, h1, h2⟩ := hex
  filter_upwards [eventually_ge_atTop t₀] with t ht
  by_contra hc
  push Not at hc
  obtain ⟨s, hs, hsn⟩ := intermediate_value_Icc' ht hR.continuousOn (show (n : ℝ) + 1 ∈ Icc (R t) (R t₀) from ⟨by linarith, h2.le⟩)
  exact hne s (h1.trans_le hs.1) hsn

theorem ae_tendsto_condPos (hL : ∀ m, 0 < m → LastPassage v d m) (hv : 0 < v) :
    ∀ᵐ b ∂Measure.pi fun _ : Fin 3 => wiener, Tendsto (condPos v d b) atTop atTop := by
  have h1 : ∀ᵐ b ∂Measure.pi fun _ : Fin 3 => wiener, ∀ n : ℕ, BddAbove {t | condPos v d b t = n + 1} := ae_all_iff.2 fun n => by
    have h := (hL (n + 1) (by positivity)).1
    rw [← map_rPath] at h
    exact (ae_of_ae_map (measurable_rPath v d).aemeasurable h).mono fun b hb => hb.2
  filter_upwards [h1, ae_integrableOn_exp_condPos hv d one_pos] with b hb hi
  exact tendsto_atTop_of_levels (continuous_condPos v d b) hb hi

end MoT.S04B1
