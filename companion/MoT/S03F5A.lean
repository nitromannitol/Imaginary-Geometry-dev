import MoT.S03F5Def
import MoT.S03F3E

/-!
# 3.F5, part A: the kernel as a series, the laws of the paths
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F5
open Anc6 S03F3 S03F1

/-! ## The kernel -/

theorem exp_neg_polar (z : ℂ) : Complex.exp (-z) = (Real.exp (-z.re) : ℂ) * Complex.exp ((-z.im : ℝ) * Complex.I) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

/-- `log |u - v|` for `|u| > |v|`. -/
theorem log_sub {z w : ℂ} (h : z.re < w.re) :
    Real.log ‖Complex.exp (-z) - Complex.exp (-w)‖ = -z.re - lser (Real.exp (-|z.re - w.re|)) (z.im - w.im) := by
  have e : Complex.exp (-z) - Complex.exp (-w) = Complex.exp (-z) *
      (1 - (Real.exp (-|z.re - w.re|) : ℂ) * Complex.exp ((z.im - w.im : ℝ) * Complex.I)) := by
    rw [mul_sub, mul_one, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, abs_of_neg (sub_neg.2 h)]
    congr 2
    apply Complex.ext <;> simp <;> ring
  have hne : (1 : ℂ) - (Real.exp (-|z.re - w.re|) : ℂ) * Complex.exp ((z.im - w.im : ℝ) * Complex.I) ≠ 0 := by
    intro h0
    have h1 := congrArg norm (sub_eq_zero.1 h0)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, norm_one,
      mul_one] at h1
    exact (lrho h.ne).ne' h1
  rw [e, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)) (norm_ne_zero_iff.2 hne),
    Complex.norm_exp, Real.log_exp, lser]
  simp

theorem log_one_sub (z w : ℂ) : Real.log ‖1 - Complex.exp (-z) * Complex.exp (-w)‖ =
    -lser (Real.exp (-(z.re + w.re))) (z.im + w.im) := by
  have e : Complex.exp (-z) * Complex.exp (-w) =
      star ((Real.exp (-(z.re + w.re)) : ℂ) * Complex.exp ((z.im + w.im : ℝ) * Complex.I)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    show _ = (starRingEnd ℂ) _
    rw [← Complex.exp_conj]
    congr 1
    apply Complex.ext <;> simp <;> ring
  have e1 : (1 : ℂ) - star ((Real.exp (-(z.re + w.re)) : ℂ) * Complex.exp ((z.im + w.im : ℝ) * Complex.I)) =
      star (1 - (Real.exp (-(z.re + w.re)) : ℂ) * Complex.exp ((z.im + w.im : ℝ) * Complex.I)) := by
    rw [star_sub, star_one]
  rw [e, e1, norm_star, lser, neg_neg]

theorem star_exp (w : ℂ) : star (Complex.exp (-w)) = Complex.exp (-star w) := by
  show (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj]; simp

theorem mixKer_lt {z w : ℂ} (h : z.re < w.re) : mixKer z w = 2 * z.re +
    (lser (Real.exp (-|z.re - w.re|)) (z.im - w.im) + lser (Real.exp (-|z.re - w.re|)) (z.im + w.im)) -
    (lser (Real.exp (-(z.re + w.re))) (z.im - w.im) + lser (Real.exp (-(z.re + w.re))) (z.im + w.im)) := by
  have h' : z.re < (star w).re := by simpa using h
  have r : (star w).re = w.re := by simp
  have i : (star w).im = -w.im := by simp
  unfold mixKer
  simp only [star_exp]
  rw [log_sub h, log_sub h', log_one_sub, log_one_sub, r, i, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem mixKer_symm (z w : ℂ) : mixKer z w = mixKer w z := by
  unfold mixKer
  simp only
  have a : ‖1 - Complex.exp (-z) * star (Complex.exp (-w))‖ = ‖1 - Complex.exp (-w) * star (Complex.exp (-z))‖ := by
    rw [← norm_star]; congr 1; simp [mul_comm]
  have b : ‖Complex.exp (-z) - star (Complex.exp (-w))‖ = ‖Complex.exp (-w) - star (Complex.exp (-z))‖ := by
    rw [← norm_star, ← norm_neg]; congr 1; simp
  rw [a, b, norm_sub_rev (Complex.exp (-z)) (Complex.exp (-w)), mul_comm (Complex.exp (-z)) (Complex.exp (-w))]

theorem cos_sum {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (y y' : ℝ) :
    HasSum (fun n : ℕ => 2 / ((n : ℝ) + 1) * ρ ^ (n + 1) * Real.cos (((n : ℝ) + 1) * y) *
      Real.cos (((n : ℝ) + 1) * y')) (lser ρ (y - y') + lser ρ (y + y')) := by
  refine ((hasSum_lser h0 h1 (y - y')).add (hasSum_lser h0 h1 (y + y'))).congr_fun fun n => ?_
  have := Real.two_mul_cos_mul_cos (((n : ℝ) + 1) * y) (((n : ℝ) + 1) * y')
  rw [mul_sub ((n : ℝ) + 1) y y', mul_add ((n : ℝ) + 1) y y']
  linear_combination (1 / ((n : ℝ) + 1) * ρ ^ (n + 1)) * this

theorem kernel_series {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) (hzw : z.re ≠ w.re) :
    HasSum (fun n : ℕ => 2 / ((n : ℝ) + 1) * (Real.exp (-(((n : ℝ) + 1) * |z.re - w.re|)) -
        Real.exp (-(((n : ℝ) + 1) * (z.re + w.re)))) *
          Real.cos (((n : ℝ) + 1) * z.im) * Real.cos (((n : ℝ) + 1) * w.im))
      (mixKer z w - 2 * min z.re w.re) := by
  have h1 := cos_sum (Real.exp_pos _).le (lrho hzw) z.im w.im
  have h2 := cos_sum (Real.exp_pos (-(z.re + w.re))).le (by rw [Real.exp_lt_one_iff]; linarith) z.im w.im
  have e : mixKer z w - 2 * min z.re w.re =
      (lser (Real.exp (-|z.re - w.re|)) (z.im - w.im) + lser (Real.exp (-|z.re - w.re|)) (z.im + w.im)) -
      (lser (Real.exp (-(z.re + w.re))) (z.im - w.im) + lser (Real.exp (-(z.re + w.re))) (z.im + w.im)) := by
    rcases lt_or_gt_of_ne hzw with h | h
    · rw [mixKer_lt h, min_eq_left h.le]; ring
    · rw [mixKer_symm, mixKer_lt h, min_eq_right h.le, abs_sub_comm w.re, add_comm w.re, add_comm w.im,
        ← lser_neg _ (w.im - z.im), ← lser_neg (Real.exp (-(z.re + w.re))) (w.im - z.im), neg_sub]
      ring
  rw [e]
  refine (h1.sub h2).congr_fun fun n => ?_
  have p : ∀ s : ℝ, Real.exp (-(((n : ℝ) + 1) * s)) = Real.exp (-s) ^ (n + 1) := fun s => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [p, p]; ring

/-! ## The paths, extended by zero to the whole line -/

/-- A path on `x ≥ 0` read as a path on the line, constant for `x ≤ 0`. -/
def lift (p : HalfPath) : C(ℝ, ℝ) where
  toFun x := p x.toNNReal
  continuous_toFun := by fun_prop

theorem lift_apply (p : HalfPath) (x : ℝ) : lift p x = p x.toNNReal := rfl

theorem measurable_lift : Measurable lift :=
  measurable_pathMap fun _ => ContinuousMap.measurable_eval _

theorem measurable_startMode (n : ℕ) : Measurable (startMode n) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (measurable_coord (t : ℝ)).sub ((measurable_coord 0).const_mul _)

theorem measurable_scale : Measurable fun w : HalfPath => √2 • w := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (ContinuousMap.measurable_eval t).const_mul _

instance : IsProbabilityMeasure mixRad := by
  unfold mixRad; infer_instance

instance (n : ℕ) : IsProbabilityMeasure (modeLaw 2 n) := by unfold modeLaw; infer_instance

instance (n : ℕ) : IsProbabilityMeasure (mixMode n) := by
  unfold mixMode; infer_instance

instance : IsProbabilityMeasure mixPaths := by unfold mixPaths; infer_instance

/-- Covariance of the radial path. -/
def covR (s t : ℝ) : ℝ := 2 * min (max s 0) (max t 0)

/-- Covariance of the `n`-th mode started at zero. -/
def covM (n : ℕ) (s t : ℝ) : ℝ :=
  2 / n * (Real.exp (-(n * |max s 0 - max t 0|)) - Real.exp (-(n * (max s 0 + max t 0))))

theorem gpath_radial : GPath (mixRad.map lift) covR := by
  have hB : IsPreBrownianReal (fun t (b : HalfPath) => b t) wiener := isWiener_wiener.toIsPreBrownianReal
  unfold mixRad
  rw [Measure.map_map measurable_lift measurable_scale]
  have e : ∀ (w : HalfPath) (t : ℝ), (lift ∘ fun w : HalfPath => √2 • w) w t = √2 * w t.toNNReal := fun _ _ => rfl
  refine gpath_map (measurable_lift.comp measurable_scale) ?_ (fun t => ?_) (fun s t => ?_) ?_
    ⟨√2, by positivity, fun t => ?_⟩
  · exact ((hB.isGaussianProcess.comp_right fun t : ℝ => t.toNNReal).smul fun _ => √2)
  · simp only [e]; rw [integral_const_mul, hB.integral_eval, mul_zero]
  · simp only [e]
    rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_fun_eval, ← mul_assoc,
      Real.mul_self_sqrt (by norm_num)]
    unfold covR
    rw [NNReal.coe_min, Real.coe_toNNReal', Real.coe_toNNReal']
  · unfold covR; fun_prop
  · unfold covR
    rw [min_self, mul_pow, Real.sq_sqrt (by norm_num)]
    have h1 : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
    nlinarith [abs_nonneg t]

theorem start_gauss {n : ℕ} (hn : 0 < n) {T : Type} (τ : T → ℝ) :
    IsGaussianProcess (fun (t : T) (Y : C(ℝ, ℝ)) => Y (τ t) - Real.exp (-(n * τ t)) * Y 0) (modeLaw 2 n) := by
  refine (gpath_mode zero_le_two hn).gauss.of_isGaussianProcess fun t => ⟨{τ t, 0},
    { toFun := fun x => x ⟨τ t, by simp⟩ - Real.exp (-(n * τ t)) * x ⟨0, by simp⟩
      map_add' := fun x y => by simp only [Pi.add_apply]; ring
      map_smul' := fun c x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }, fun Y => by simp⟩

theorem start_mean {n : ℕ} (hn : 0 < n) (s : ℝ) :
    ∫ Y : C(ℝ, ℝ), (Y s - Real.exp (-(n * s)) * Y 0) ∂modeLaw 2 n = 0 := by
  have H := gpath_mode (v := 2) zero_le_two hn
  rw [integral_sub ((H.memLp s).integrable one_le_two) (((H.memLp 0).integrable one_le_two).const_mul _),
    integral_const_mul, H.mean, H.mean]; ring

theorem start_cov {n : ℕ} (hn : 0 < n) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cov[fun Y : C(ℝ, ℝ) => Y s - Real.exp (-(n * s)) * Y 0, fun Y : C(ℝ, ℝ) => Y t - Real.exp (-(n * t)) * Y 0;
      modeLaw 2 n] = 2 / n * (Real.exp (-(n * |s - t|)) - Real.exp (-(n * (s + t)))) := by
  have H := gpath_mode (v := 2) zero_le_two hn
  have m : ∀ (c u : ℝ), MemLp (fun Y : C(ℝ, ℝ) => c * Y u) 2 (modeLaw 2 n) := fun c u => (H.memLp u).const_mul c
  have h12 : MemLp (fun Y : C(ℝ, ℝ) => Y t - Real.exp (-(n * t)) * Y 0) 2 (modeLaw 2 n) :=
    (H.memLp t).sub (m _ _)
  rw [covariance_fun_sub_left (H.memLp s) (m _ _) h12,
    covariance_fun_sub_right (H.memLp s) (H.memLp t) (m _ _),
    covariance_fun_sub_right (m _ _) (H.memLp t) (m _ _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, H.cov, covO]
  have e1 : Real.exp (-(n * (s + t))) = Real.exp (-(n * s)) * Real.exp (-(n * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, sub_zero, zero_sub, abs_neg, abs_of_nonneg hs, abs_of_nonneg ht, sub_self, abs_zero, mul_zero, neg_zero,
    Real.exp_zero]
  ring

theorem gpath_start {n : ℕ} (hn : 0 < n) : GPath ((mixMode n).map lift) (covM n) := by
  unfold mixMode
  rw [Measure.map_map measurable_lift (measurable_startMode n)]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : ∀ (Y : C(ℝ, ℝ)) (t : ℝ), (lift ∘ startMode n) Y t = Y (max t 0) - Real.exp (-(n * max t 0)) * Y 0 := by
    intro Y t
    show Y (t.toNNReal : ℝ) - Real.exp (-(n * (t.toNNReal : ℝ))) * Y 0 = _
    rw [Real.coe_toNNReal']
  refine gpath_map (measurable_lift.comp (measurable_startMode n)) ?_ (fun t => ?_) (fun s t => ?_) ?_
    ⟨√(2 / n), by positivity, fun t => ?_⟩
  · simp only [e]; exact start_gauss hn fun t => max t 0
  · simp only [e]; exact start_mean hn _
  · simp only [e]; exact start_cov hn (le_max_right _ _) (le_max_right _ _)
  · unfold covM; fun_prop
  · unfold covM
    rw [mul_pow, Real.sq_sqrt (by positivity), sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := Real.exp_pos (-(n * (max t 0 + max t 0)))
    nlinarith [abs_nonneg t]

theorem mode_spec {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (mixMode n) ∧
    IsGaussianProcess (fun (t : ℝ≥0) (X : HalfPath) => X t) (mixMode n) ∧
    (∀ t, ∫ X, X t ∂mixMode n = 0) ∧
    ∀ s t : ℝ≥0, cov[fun X => X s, fun X => X t; mixMode n] =
      2 / n * (Real.exp (-(n * |(s : ℝ) - t|)) - Real.exp (-(n * ((s : ℝ) + t)))) := by
  have hm := measurable_startMode n
  have ev : ∀ t : ℝ≥0, Measurable fun X : HalfPath => X t := fun t => ContinuousMap.measurable_eval t
  refine ⟨inferInstance, ⟨fun I => ?_⟩, fun t => ?_, fun s t => ?_⟩
  · have hr : Measurable fun X : HalfPath => I.restrict fun t => X t := measurable_pi_iff.2 fun i => ev _
    refine ⟨hr.aemeasurable, ?_⟩
    have e := Measure.map_map (μ := modeLaw 2 n) hr hm
    show IsGaussian ((mixMode n).map fun X : HalfPath => I.restrict fun t => X t)
    unfold mixMode
    rw [e]
    exact ((start_gauss hn fun t : ℝ≥0 => (t : ℝ)).hasGaussianLaw I).isGaussian_map
  · unfold mixMode
    rw [integral_map hm.aemeasurable (ev t).aestronglyMeasurable]; exact start_mean hn t
  · unfold mixMode
    rw [covariance_map (ev s).aestronglyMeasurable (ev t).aestronglyMeasurable hm.aemeasurable]
    exact start_cov hn s.2 t.2

end MoT.S03F5
