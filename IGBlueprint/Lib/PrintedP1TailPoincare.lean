import IGBlueprint.Lib.PrintedP1GreenContinua

/-!
# A Poincaré inequality on discs larger than the set of zeros

A function which vanishes on a connected set through `p` leaving the disc of radius `S` about `p`
has, on every larger disc about `p`, a square integral bounded by its Dirichlet integral. This
follows from the inequality on the disc of radius `S` by dilation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ContDiff

namespace IGBlueprint.PrintedIV.Tail

lemma integral_comp_dilate (g : ℂ → ℝ) (p : ℂ) {t : ℝ} (_ht : 0 < t) :
    ∫ x : ℂ, g (p + t • (x - p)) = (t ^ 2)⁻¹ * ∫ x, g x := by
  rw [integral_sub_right_eq_self (fun y : ℂ => g (p + t • y)) p,
    Measure.integral_comp_smul volume (fun y : ℂ => g (p + y)) t,
    Complex.finrank_real_complex, abs_of_nonneg (inv_nonneg.2 (sq_nonneg t)), smul_eq_mul,
    integral_add_left_eq_self g p]

/-- **Poincaré on a larger disc.** -/
theorem poincare_big {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) {R : Set ℂ}
    (hR : IsPreconnected R) {p q : ℂ} (hp : p ∈ R) (hq : q ∈ R) {S T : ℝ} (hS0 : 0 < S)
    (hS : S ≤ ‖q - p‖) (hST : S ≤ T) (hf0 : ∀ z ∈ R, f z = 0) :
    ∫ z in ball p T, f z ^ 2
      ≤ (T / S) ^ 2 * (8 * π ^ 2 * S ^ 2 + 2 * T ^ 2) * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
  have hT : 0 < T := hS0.trans_le hST
  set l : ℝ := S / T with hl
  have l0 : 0 < l := div_pos hS0 hT
  have l1 : l ≤ 1 := (div_le_one hT).2 hST
  set D : ℂ → ℝ := fun z => ‖fderiv ℝ f z‖ ^ 2 with hD
  have Dc : Continuous D := (hf.continuous_fderiv one_ne_zero).norm.pow 2
  have Ds : HasCompactSupport D :=
    (hfc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
  have Di : Integrable D := Dc.integrable_of_hasCompactSupport Ds
  have D0 : ∀ z, 0 ≤ D z := fun z => sq_nonneg _
  set E : ℝ := ∫ z, D z with hE
  have E0 : 0 ≤ E := integral_nonneg D0
  set γ : ℂ → ℝ → ℂ := fun x t => p + t • (x - p) with hγ
  have γc : Continuous fun z : ℂ × ℝ => γ z.1 z.2 :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have point : ∀ x ∈ ball p T, f x ^ 2 ≤ 2 * f (γ x l) ^ 2 + 2 * T ^ 2 * ∫ t in l..1, D (γ x t) := by
    intro x hx
    have xT : ‖x - p‖ ≤ T := by
      rw [← dist_eq_norm]; exact (mem_ball.1 hx).le
    have gc : Continuous fun t => γ x t := γc.comp (continuous_const.prodMk continuous_id)
    have d : ∀ t : ℝ, HasDerivAt (fun t => f (γ x t)) (fderiv ℝ f (γ x t) (x - p)) t := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => γ x t) (x - p) t := by
        have h2 := ((hasDerivAt_id t).smul_const (x - p)).const_add p
        rw [one_smul] at h2
        exact h2
      exact (hf.differentiable one_ne_zero (γ x t)).hasFDerivAt.comp_hasDerivAt t h1
    have dc : Continuous fun t => fderiv ℝ f (γ x t) (x - p) :=
      ((hf.continuous_fderiv one_ne_zero).comp gc).clm_apply continuous_const
    have ftc : ∫ t in l..1, fderiv ℝ f (γ x t) (x - p) = f x - f (γ x l) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
        (dc.intervalIntegrable _ _)]
      simp [hγ]
    set I : ℝ := ∫ t in l..1, ‖fderiv ℝ f (γ x t)‖ with hI
    have nc : Continuous fun t => ‖fderiv ℝ f (γ x t)‖ :=
      ((hf.continuous_fderiv one_ne_zero).comp gc).norm
    have I0 : 0 ≤ I := intervalIntegral.integral_nonneg l1 fun _ _ => norm_nonneg _
    have b1 : |f x - f (γ x l)| ≤ T * I := by
      rw [← ftc, ← Real.norm_eq_abs, hI, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le l1 (Eventually.of_forall fun t _ => ?_)
        ((nc.const_mul T).intervalIntegrable _ _)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right xT (norm_nonneg _)
    have Dt : Continuous fun t => D (γ x t) := Dc.comp gc
    set J : ℝ := ∫ t in l..1, D (γ x t) with hJ
    have J0 : 0 ≤ J := intervalIntegral.integral_nonneg l1 fun _ _ => D0 _
    have cs : I ^ 2 ≤ J := by
      have h : 0 ≤ ∫ t in l..1, (‖fderiv ℝ f (γ x t)‖ - I) ^ 2 :=
        intervalIntegral.integral_nonneg l1 fun _ _ => sq_nonneg _
      have i1 : IntervalIntegrable (fun t => D (γ x t) - 2 * I * ‖fderiv ℝ f (γ x t)‖) volume l 1 :=
        (Dt.sub (nc.const_mul _)).intervalIntegrable _ _
      have e : ∫ t in l..1, (‖fderiv ℝ f (γ x t)‖ - I) ^ 2 = J - 2 * I * I + (1 - l) * I ^ 2 := by
        have e1 : ∀ t, (‖fderiv ℝ f (γ x t)‖ - I) ^ 2
            = (D (γ x t) - 2 * I * ‖fderiv ℝ f (γ x t)‖) + I ^ 2 := fun t => by
          simp only [hD]; ring
        simp only [e1]
        rw [intervalIntegral.integral_add i1 intervalIntegrable_const,
          intervalIntegral.integral_sub (Dt.intervalIntegrable _ _)
            ((nc.const_mul _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      rw [e] at h
      nlinarith [sq_nonneg I, l0.le]
    have b2 : (f x - f (γ x l)) ^ 2 ≤ T ^ 2 * J := by
      have h := pow_le_pow_left₀ (abs_nonneg _) b1 2
      rw [sq_abs, mul_pow] at h
      exact h.trans (mul_le_mul_of_nonneg_left cs (sq_nonneg _))
    nlinarith [sq_nonneg (f x - 2 * f (γ x l))]
  -- integrate over the disc
  have fc := hf.continuous
  have low : ∫ x in ball p T, f (γ x l) ^ 2 ≤ (l ^ 2)⁻¹ * (4 * π ^ 2 * S ^ 2 * E) := by
    have e : (ball p T).indicator (fun x => f (γ x l) ^ 2)
        = fun x => (ball p S).indicator (fun y => f y ^ 2) (γ x l) := by
      funext x
      have iff : γ x l ∈ ball p S ↔ x ∈ ball p T := by
        have S_eq : S = l * T := by rw [hl, div_mul_cancel₀ _ hT.ne']
        simp only [mem_ball, dist_eq_norm, hγ, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg l0.le]
        rw [S_eq]
        exact mul_lt_mul_iff_right₀ l0
      by_cases hx : x ∈ ball p T
      · rw [indicator_of_mem hx, indicator_of_mem (iff.2 hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (iff.1 h)]
    rw [← integral_indicator measurableSet_ball, e]
    rw [integral_comp_dilate _ p l0, integral_indicator measurableSet_ball]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _))
    refine (IGBlueprint.PrintedIV.Holes.poincare_disc hf hR hp hq hS0.le hS hf0).trans ?_
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral Di (Eventually.of_forall D0))
      (by positivity)
  have : IsFiniteMeasure (volume.restrict (ball p T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have prodi : Integrable (fun z : ℂ × ℝ => D (γ z.1 z.2))
      ((volume.restrict (ball p T)).prod (volume.restrict (Ioc l 1))) := by
    rw [Measure.prod_restrict]
    exact ((Dc.comp γc).continuousOn.integrableOn_compact
      ((isCompact_closedBall p T).prod (isCompact_Icc (a := l) (b := 1)))).mono_set
      (prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  have mid : ∫ x in ball p T, ∫ t in l..1, D (γ x t) ≤ (l ^ 2)⁻¹ * E := by
    simp only [intervalIntegral.integral_of_le l1]
    rw [integral_integral_swap prodi]
    have h : ∀ t ∈ Ioc l 1, ∫ x in ball p T, D (γ x t) ≤ (l ^ 2)⁻¹ * E := fun t ht => by
      have t0 : 0 < t := l0.trans ht.1
      have i : Integrable fun x => D (γ x t) := by
        obtain ⟨ρ, sub⟩ := Ds.isBounded.subset_closedBall p
        refine (Dc.comp (γc.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall p (l⁻¹ * ρ)) fun x hx => ?_)
        by_contra h0
        refine hx ?_
        have h1 := sub (subset_tsupport D h0)
        rw [mem_closedBall, dist_eq_norm] at h1 ⊢
        simp only [hγ, Function.comp_def, id_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t0.le] at h1
        rw [inv_mul_eq_div, le_div_iff₀ l0, mul_comm]
        exact (mul_le_mul_of_nonneg_right ht.1.le (norm_nonneg _)).trans h1
      refine (setIntegral_le_integral i (Eventually.of_forall fun x => D0 _)).trans ?_
      rw [integral_comp_dilate D p t0]
      refine mul_le_mul_of_nonneg_right ?_ E0
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ l0.le ht.1.le 2)
    refine (setIntegral_mono_on prodi.integral_prod_right (integrableOn_const (by simp))
      measurableSet_Ioc h).trans ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le l1, smul_eq_mul]
    exact mul_le_of_le_one_left (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) E0) (by linarith)
  have i1 : IntegrableOn (fun x => f x ^ 2) (ball p T) :=
    ((fc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall p T)).mono_set
      ball_subset_closedBall
  have i2 : IntegrableOn (fun x => f (γ x l) ^ 2) (ball p T) :=
    (((fc.comp (γc.comp (continuous_id.prodMk continuous_const))).pow 2).continuousOn
      |>.integrableOn_compact (isCompact_closedBall p T)).mono_set ball_subset_closedBall
  have i3 : IntegrableOn (fun x => ∫ t in l..1, D (γ x t)) (ball p T) := by
    simp only [intervalIntegral.integral_of_le l1]
    exact prodi.integral_prod_left
  have total : ∫ x in ball p T, f x ^ 2
      ≤ 2 * (∫ x in ball p T, f (γ x l) ^ 2)
        + 2 * T ^ 2 * ∫ x in ball p T, ∫ t in l..1, D (γ x t) := by
    have i4 : IntegrableOn (fun x => 2 * f (γ x l) ^ 2) (ball p T) := i2.const_mul 2
    have i5 : IntegrableOn (fun x => 2 * T ^ 2 * ∫ t in l..1, D (γ x t)) (ball p T) :=
      i3.const_mul _
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i4 i5]
    exact setIntegral_mono_on i1 (i4.add i5) measurableSet_ball point
  have a := mul_le_mul_of_nonneg_left low (show (0:ℝ) ≤ 2 by norm_num)
  have b := mul_le_mul_of_nonneg_left mid (show (0:ℝ) ≤ 2 * T ^ 2 by positivity)
  refine (total.trans (add_le_add a b)).trans_eq ?_
  have e : (l ^ 2)⁻¹ = (T / S) ^ 2 := by rw [hl, ← inv_pow, inv_div]
  rw [e]; ring

end IGBlueprint.PrintedIV.Tail
