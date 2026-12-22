import IGBlueprint.Lib.N39_3FinDefs
import IGBlueprint.Lib.N26_3FinCap

/-!
# Node 39.3: a fork of small cost does not come near the obstacle

`lam_ge`: the weight of `J` at distance less than `2⁻ⁿ` is at least `(n + 1)²`. `hit`: if `cost g J` is small, then `g < 1/2` on `J`
(polar coordinates around the point, and Cauchy-Schwarz with the weight).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N30_2AnnulusEnergy (lintegral_polar_radius)

theorem measurable_lam (J : Set ℂ) : Measurable (lam J) := by
  classical
  refine measurable_const.add (Measurable.ennreal_tsum fun k => ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  have e : {w : ℂ | ∃ v ∈ J, ‖w - v‖ < (1 / 2 : ℝ) ^ (k + 1)} = ⋃ v ∈ J, ball v ((1 / 2 : ℝ) ^ (k + 1)) := by
    ext w; simp [dist_eq_norm]
  rw [e]
  exact (isOpen_biUnion fun _ _ => isOpen_ball).measurableSet

theorem one_le_lam (J : Set ℂ) (w : ℂ) : 1 ≤ lam J w := le_self_add

theorem sum_odd (n : ℕ) : (1 : ℝ≥0∞) + ∑ k ∈ Finset.range n, (2 * k + 3 : ℝ≥0∞) = (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; push_cast; ring

theorem lam_ge {J : Set ℂ} {x w : ℂ} (hx : x ∈ J) {n : ℕ} (h : ‖w - x‖ < (1 / 2 : ℝ) ^ n) : ((n : ℝ≥0∞) + 1) ^ 2 ≤ lam J w := by
  classical
  rw [← sum_odd, lam]
  gcongr
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) (ENNReal.sum_le_tsum (Finset.range n))
  rw [ite_eq_left]
  exact ⟨x, hx, h.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_range.1 hk))⟩

/-- The value at a point is an average of the gradient on the rays. -/
theorem ray_bound {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : ℂ) :
    ENNReal.ofReal (2 * π) * ‖g x‖ₑ ≤ ∫⁻ w, ‖fderiv ℝ g w‖ₑ * ENNReal.ofReal (‖w - x‖⁻¹) := by
  have hD : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hm : Measurable fun w => ‖fderiv ℝ g w‖ₑ * ENNReal.ofReal (‖w - x‖⁻¹) := by fun_prop
  rw [lintegral_polar_radius x hm]
  have h1 : ∀ θ : ℝ, ‖g x‖ₑ ≤ ∫⁻ r in Ioi (0 : ℝ), ‖fderiv ℝ g (circleMap x r θ)‖ₑ := by
    intro θ
    set γ : ℝ → ℂ := fun r => circleMap x r θ with hγ
    have hγ' : ∀ r, HasDerivAt γ (Complex.exp (θ * Complex.I)) r := by
      intro r
      have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.exp (θ * Complex.I)) (1 * Complex.exp (θ * Complex.I)) r :=
        (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const _
      simpa [hγ, circleMap] using h2.const_add x
    have hd : ∀ r, HasDerivAt (g ∘ γ) (fderiv ℝ g (γ r) (Complex.exp (θ * Complex.I))) r := fun r =>
      ((hg.differentiable one_ne_zero) (γ r)).hasFDerivAt.comp_hasDerivAt r (hγ' r)
    have hγc : Continuous γ := by simp only [hγ, circleMap]; fun_prop
    have hcont : Continuous fun r => fderiv ℝ g (γ r) (Complex.exp (θ * Complex.I)) := (hD.comp hγc).clm_apply continuous_const
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
    set T : ℝ := |R| + ‖x‖ + 1 with hT
    have hT0 : 0 < T := by positivity
    have hgT : g (γ T) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => ?_
      have h3 := hR _ h
      have h4 : ‖γ T - x‖ = T := by simp [hγ, abs_of_pos hT0]
      have h5 := norm_sub_le (γ T) x
      have h6 := le_abs_self R
      linarith
    have h7 : g x = -∫ r in (0 : ℝ)..T, fderiv ℝ g (γ r) (Complex.exp (θ * Complex.I)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hcont.intervalIntegrable _ _)]
      have h0 : γ 0 = x := by simp [hγ]
      rw [Function.comp_apply, Function.comp_apply, hgT, h0]; ring
    rw [h7, enorm_neg, intervalIntegral.integral_of_le hT0.le]
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun r => ?_).trans
      (lintegral_mono_set Ioc_subset_Ioi_self))
    have h8 := (fderiv ℝ g (γ r)).le_opENorm (Complex.exp (θ * Complex.I))
    have h9 : ‖Complex.exp (θ * Complex.I)‖ₑ = 1 := by
      rw [← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]
    rwa [h9, mul_one] at h8
  calc ENNReal.ofReal (2 * π) * ‖g x‖ₑ = ∫⁻ _ in Ioo (-π) π, ‖g x‖ₑ := by
        rw [setLIntegral_const, Real.volume_Ioo, mul_comm]; congr 2; ring
    _ ≤ ∫⁻ θ in Ioo (-π) π, ∫⁻ r in Ioi (0 : ℝ), ‖fderiv ℝ g (circleMap x r θ)‖ₑ := lintegral_mono fun θ => h1 θ
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, ‖fderiv ℝ g (circleMap x r θ)‖ₑ := by
        refine lintegral_lintegral_swap ?_
        refine Measurable.aemeasurable ?_
        refine (hD.comp ?_).enorm.measurable
        simp only [circleMap]; fun_prop
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        refine lintegral_congr fun θ => ?_
        have hr0 : 0 < r := hr
        have hn : ‖circleMap x r θ - x‖ = r := by simp [abs_of_pos hr0]
        rw [hn, mul_left_comm, ← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne', ENNReal.ofReal_one, mul_one]

/-- The integral of the inverse square of the distance, with the weight of a set through the centre. -/
theorem weight_int (R : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ (J : Set ℂ) (x : ℂ), x ∈ J →
    ∫⁻ w in ball (0 : ℂ) R, ENNReal.ofReal (‖w - x‖⁻¹) ^ 2 * (lam J w)⁻¹ ≤ ENNReal.ofReal K := by
  have hs : Summable fun n : ℕ => 2 * π * Real.log 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  set K₀ := ∑' n : ℕ, 2 * π * Real.log 2 * (1 / ((n : ℝ) + 1) ^ 2) with hK₀
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK0 : 0 ≤ K₀ := tsum_nonneg fun n => by positivity
  refine ⟨K₀ + (volume (ball (0 : ℂ) R)).toReal + 1, by positivity, fun J x hx => ?_⟩
  set F : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (‖w - x‖⁻¹) ^ 2 * (lam J w)⁻¹ with hF
  let A : ℕ → Set ℂ := fun n => {w : ℂ | ‖w - x‖ ∈ Ioo ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ n)}
  let S : Set ℂ := {x} ∪ ⋃ n : ℕ, sphere x ((1 / 2 : ℝ) ^ n)
  have hS : volume S = 0 := by
    refine measure_union_null (measure_singleton x) (measure_iUnion_null fun n => ?_)
    exact Measure.addHaar_sphere volume x _
  have hcov : ball (0 : ℂ) R ⊆ S ∪ ((⋃ n, A n) ∪ {w ∈ ball (0 : ℂ) R | 1 ≤ ‖w - x‖}) := by
    intro w hw
    by_cases h1 : 1 ≤ ‖w - x‖
    · exact Or.inr (Or.inr ⟨hw, h1⟩)
    by_cases h0 : w = x
    · exact Or.inl (Or.inl h0)
    push Not at h1
    have hp : 0 < ‖w - x‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hp h1.le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rcases hn2.lt_or_eq with h3 | h3
    · exact Or.inr (Or.inl (mem_iUnion.2 ⟨n, hn1, h3⟩))
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨n, by rw [mem_sphere, dist_eq_norm]; exact h3⟩))
  have hA : ∀ n, ∫⁻ w in A n, F w ≤ ENNReal.ofReal (2 * π * Real.log 2 * (1 / ((n : ℝ) + 1) ^ 2)) := by
    intro n
    have hAm : MeasurableSet (A n) := (continuous_id.sub continuous_const).norm.measurable measurableSet_Ioo
    have h3 : ∀ w ∈ A n, F w ≤ ENNReal.ofReal (1 / ‖w - x‖ ^ 2) * ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
      intro w hw
      have h4 := lam_ge hx hw.2
      rw [hF]
      dsimp only
      gcongr
      · rw [← ENNReal.ofReal_pow (by positivity)]
        simp
      · rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
        refine ENNReal.inv_le_inv.2 (le_trans (le_of_eq ?_) h4)
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num)]
        simp
    refine (setLIntegral_mono (g := fun w => ENNReal.ofReal (1 / ‖w - x‖ ^ 2) * ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2))
      (by fun_prop) h3).trans ?_
    rw [lintegral_mul_const _ (by fun_prop), N26_3Fin.annulus_weight x (by positivity)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ), ← ENNReal.ofReal_mul (by
        refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
        rw [pow_succ]; field_simp; norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    congr 3
    rw [pow_succ]; field_simp
  calc ∫⁻ w in ball (0 : ℂ) R, F w ≤ ∫⁻ w in S ∪ ((⋃ n, A n) ∪ {w ∈ ball (0 : ℂ) R | 1 ≤ ‖w - x‖}), F w := lintegral_mono_set hcov
    _ ≤ (∫⁻ w in S, F w) + ((∫⁻ w in ⋃ n, A n, F w) + ∫⁻ w in {w ∈ ball (0 : ℂ) R | 1 ≤ ‖w - x‖}, F w) :=
        (lintegral_union_le _ _ _).trans (add_le_add_right (lintegral_union_le _ _ _) _)
    _ ≤ 0 + (ENNReal.ofReal K₀ + volume (ball (0 : ℂ) R)) := by
        refine add_le_add (le_of_eq (setLIntegral_measure_zero _ _ hS)) (add_le_add ?_ ?_)
        · refine (lintegral_iUnion_le _ _).trans ((ENNReal.tsum_le_tsum hA).trans (le_of_eq ?_))
          rw [hK₀, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
        · have hm : MeasurableSet {w ∈ ball (0 : ℂ) R | 1 ≤ ‖w - x‖} :=
            measurableSet_ball.inter (measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable)
          refine (setLIntegral_mono (g := fun _ => 1) measurable_const fun w hw => ?_).trans ?_
          · refine mul_le_one' (pow_le_one' ?_ _) (ENNReal.inv_le_one.2 (one_le_lam J w))
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hw.2)
          · rw [setLIntegral_const, one_mul]
            exact measure_mono fun w hw => hw.1
    _ ≤ _ := by
        rw [zero_add]
        conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : ℂ)) (r := R)).ne]
        rw [← ENNReal.ofReal_add hK0 ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **A fork of small cost does not meet the region `g ≥ 1/2`.** -/
theorem hit (R : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ g : ℂ → ℝ, smooth g → HasCompactSupport g → tsupport g ⊆ ball 0 R →
    ∀ J : Set ℂ, cost g J ≤ ENNReal.ofReal c → ∀ x ∈ J, g x < 1 / 2 := by
  obtain ⟨K, hK, hKi⟩ := weight_int R
  refine ⟨1 / K, by positivity, fun g hg hgc hgR J hJ x hx => ?_⟩
  have h1 := ray_bound (hg.of_le (by simp)) hgc x
  have hD : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hl := measurable_lam J
  have h2 : ∫⁻ w, ‖fderiv ℝ g w‖ₑ * ENNReal.ofReal (‖w - x‖⁻¹) ≤
      (cost g J) ^ (1 / 2 : ℝ) * (ENNReal.ofReal K) ^ (1 / 2 : ℝ) := by
    have hfin : ∀ᵐ w, ‖fderiv ℝ g w‖ₑ ^ 2 * lam J w < ∞ :=
      ae_lt_top ((hD.enorm.measurable.pow_const 2).mul hl) (hJ.trans_lt ENNReal.ofReal_lt_top).ne
    have h3 : ∀ᵐ w, ‖fderiv ℝ g w‖ₑ * ENNReal.ofReal (‖w - x‖⁻¹) =
        (‖fderiv ℝ g w‖ₑ * lam J w ^ (1 / 2 : ℝ)) *
          (ball (0 : ℂ) R).indicator (fun w => ENNReal.ofReal (‖w - x‖⁻¹) * (lam J w)⁻¹ ^ (1 / 2 : ℝ)) w := by
      filter_upwards [hfin] with w hw4
      by_cases h0 : fderiv ℝ g w = 0
      · have h0' : ‖fderiv ℝ g w‖ₑ = 0 := by rw [h0, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
        rw [h0', zero_mul, zero_mul, zero_mul]
      have hw : w ∈ ball (0 : ℂ) R := hgR (tsupport_fderiv_subset ℝ (subset_tsupport _ h0))
      have h4 : lam J w ≠ ∞ := by
        intro h
        rw [h, ENNReal.mul_top (pow_ne_zero 2 (fun hh => h0 (by
          rw [← ofReal_norm] at hh
          exact norm_eq_zero.1 (le_antisymm (ENNReal.ofReal_eq_zero.1 hh) (norm_nonneg _)))))] at hw4
        exact lt_irrefl _ hw4
      rw [indicator_of_mem hw]
      have h5 : lam J w ^ (1 / 2 : ℝ) * (lam J w)⁻¹ ^ (1 / 2 : ℝ) = 1 := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_inv_cancel (zero_lt_one.trans_le (one_le_lam J w)).ne' h4,
          ENNReal.one_rpow]
      calc _ = ‖fderiv ℝ g w‖ₑ * ENNReal.ofReal (‖w - x‖⁻¹) * 1 := (mul_one _).symm
        _ = _ := by rw [← h5]; ring
    rw [lintegral_congr_ae h3]
    have hm2 : Measurable fun w => ENNReal.ofReal (‖w - x‖⁻¹) * (lam J w)⁻¹ ^ (1 / 2 : ℝ) := by fun_prop
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (hD.enorm.measurable.mul (hl.pow_const _)).aemeasurable (hm2.indicator measurableSet_ball).aemeasurable).trans ?_
    have hsq : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a => by
      rw [← ENNReal.rpow_mul]; norm_num
    refine mul_le_mul' (ENNReal.rpow_le_rpow (lintegral_mono fun w => ?_) (by norm_num)) (ENNReal.rpow_le_rpow ?_ (by norm_num))
    · change (‖fderiv ℝ g w‖ₑ * lam J w ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤ _
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq, ENNReal.rpow_two]
    · refine le_trans (le_of_eq ?_) (hKi J x hx)
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ ball (0 : ℂ) R
      · rw [indicator_of_mem hw, indicator_of_mem hw, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq, ENNReal.rpow_two]
      · rw [indicator_of_notMem hw, indicator_of_notMem hw, ENNReal.zero_rpow_of_pos (by norm_num)]
  have h6 : ENNReal.ofReal (2 * π) * ‖g x‖ₑ ≤ 1 := by
    refine h1.trans (h2.trans ?_)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    refine ENNReal.rpow_le_one ?_ (by norm_num)
    refine (mul_le_mul_left hJ _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hK.ne', ENNReal.ofReal_one]
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h6
  have h7 := le_abs_self (g x)
  rw [Real.norm_eq_abs] at h6
  nlinarith [Real.pi_gt_three, abs_nonneg (g x)]

end IGBlueprint.Lib.N39_3Fin
