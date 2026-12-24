import IGBlueprint.Lib.N78_KmiId

/-!
# Node 78.1: the pieces of a test near a thin trace, with absolute values

`near_abs`: given the curve, the sum over the pieces of a test which meet the trace of the conditional means of the ABSOLUTE
VALUES of the field on the pieces tends to zero with the scale. The proof is that of `mean_identity` (`N78_KmiId`), with the
absolute value inside the integral (`kernel_abs_sq`, `pieces_abs`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Kmv

open IGBlueprint IGBlueprint.E3 InteractingSLE.WangWu IGBlueprint.Lib.N78_Kmi

theorem kernel_abs_sq {μ : Measure (Curve × HField)} [IsProbabilityMeasure μ] {φ : Test hWin}
    (hφ : MemLp (fun T : HField => T φ) 2 (μ.map Prod.snd)) :
    ∫⁻ c, ‖∫ T, |T φ| ∂μ.condKernel c‖ₑ ^ 2 ∂μ.map Prod.fst ≤ ENNReal.ofReal (∫ T, (T φ) ^ 2 ∂μ.map Prod.snd) := by
  have hm : Measurable fun T : HField => T φ := LQGMetric.measurable_distOn_apply φ
  have hm2 : Measurable fun T : HField => ‖T φ‖ₑ ^ 2 := hm.enorm.pow_const 2
  have hdis : μ.map Prod.fst ⊗ₘ μ.condKernel = μ := μ.disintegrate μ.condKernel
  have e : ∫⁻ c, ∫⁻ T, ‖T φ‖ₑ ^ 2 ∂μ.condKernel c ∂μ.map Prod.fst = ENNReal.ofReal (∫ T, (T φ) ^ 2 ∂μ.map Prod.snd) := by
    have h1 := Measure.lintegral_compProd (μ := μ.map Prod.fst) (κ := μ.condKernel)
      (f := fun p : Curve × HField => ‖p.2 φ‖ₑ ^ 2) (hm2.comp measurable_snd)
    rw [hdis] at h1
    rw [← h1, ofReal_integral_eq_lintegral_ofReal hφ.integrable_sq (Eventually.of_forall fun T => sq_nonneg _),
      lintegral_map (hm.pow_const 2).ennreal_ofReal measurable_snd]
    refine lintegral_congr fun p => ?_
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]
  rw [← e]
  refine lintegral_mono fun c => (enorm_integral_sq_le _ (continuous_abs.measurable.comp hm).aestronglyMeasurable).trans (le_of_eq ?_)
  exact lintegral_congr fun T => by simp only [Function.comp, Real.enorm_abs]

/-- `pieces_sq` with absolute values. -/
theorem pieces_abs (k : ℝ) (hk : 0 < k) (w : Word) (hw : w.ordered)
    (μ : Measure (Curve × HField)) [IsProbabilityMeasure μ] (hμ : μ.map Prod.snd = (paired k w).map Prod.snd)
    (φ : Test hWin) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ c ∂μ.map Prod.fst, ∃ S : ℝ, 0 ≤ S ∧ ∀ n : ℕ,
      ENNReal.ofReal (4 ^ n) * ∑ j ∈ pouIdx (scaleIdx R n), ‖∫ u, |u (pouTest φ n j)| ∂μ.condKernel c‖ₑ ^ 2 ≤
        ENNReal.ofReal (S * (n + 1) ^ 3) := by
  obtain ⟨A, hA, h⟩ := field_sq_le k w (R := 2 * (R + 1)) (by positivity)
  obtain ⟨B, hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hs : μ.map Prod.snd = w.field k := hμ.trans (N4_1.paired_snd' hk hw)
  have hp : ∀ (n : ℕ), ∀ j ∈ pouIdx (scaleIdx R n), MemLp (fun T : HField => T (pouTest φ n j)) 2 (μ.map Prod.snd) ∧
      ∫ T, (T (pouTest φ n j)) ^ 2 ∂μ.map Prod.snd ≤ A * B ^ 2 / 16 ^ n * (n + 1) := fun n j hj => by
    rw [hs]
    refine h n _ B _ (centre_le hR hj) (fun z => ?_) fun z hz => ?_
    · rw [pouTest_apply, abs_mul]
      calc |φ z| * |pouSq n j z| ≤ B * 1 :=
            mul_le_mul (hB z) (abs_pouSq_le_one n j z) (abs_nonneg _) ((norm_nonneg _).trans (hB z))
        _ = B := mul_one B
    · rw [pouTest_apply, pouSq_eq_zero_of_notMem_ball hz, mul_zero]
  have hm : ∀ ψ : Test hWin, Measurable fun c => ∫ u, |u ψ| ∂μ.condKernel c := fun ψ =>
    ((continuous_abs.measurable.comp (LQGMetric.measurable_distOn_apply ψ)).stronglyMeasurable.integral_kernel
      (κ := μ.condKernel)).measurable
  refine ae_growth (A := A * B ^ 2 * (2 * R + 3) ^ 2) (fun n => (Finset.measurable_sum _ fun j _ => (hm _).enorm.pow_const 2).const_mul _) fun n => ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => (hm _).enorm.pow_const 2),
    lintegral_finsetSum _ fun j _ => (hm _).enorm.pow_const 2]
  calc ENNReal.ofReal (4 ^ n) * ∑ j ∈ pouIdx (scaleIdx R n), ∫⁻ c, ‖∫ u, |u (pouTest φ n j)| ∂μ.condKernel c‖ₑ ^ 2 ∂μ.map Prod.fst
      ≤ ENNReal.ofReal (4 ^ n) * ∑ _j ∈ pouIdx (scaleIdx R n), ENNReal.ofReal (A * B ^ 2 / 16 ^ n * (n + 1)) := by
        gcongr with j hj
        exact (kernel_abs_sq (hp n j hj).1).trans (ENNReal.ofReal_le_ofReal (hp n j hj).2)
    _ = ENNReal.ofReal (4 ^ n * ((pouIdx (scaleIdx R n)).card * (A * B ^ 2 / 16 ^ n * (n + 1)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (p := (4 : ℝ) ^ n) (by positivity),
          ENNReal.ofReal_mul (p := ((pouIdx (scaleIdx R n)).card : ℝ)) (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h16 : (16 : ℝ) ^ n = 4 ^ n * 4 ^ n := by rw [← mul_pow]; norm_num
        calc 4 ^ n * (((pouIdx (scaleIdx R n)).card : ℝ) * (A * B ^ 2 / 16 ^ n * (n + 1)))
            ≤ 4 ^ n * (((2 * R + 3) ^ 2 * 4 ^ n) * (A * B ^ 2 / 16 ^ n * (n + 1))) := by
              gcongr
              exact card_pouIdx_scaleIdx_le hR n
          _ = _ := by rw [h16]; field_simp

/-- **The pieces near the trace carry nothing**, with absolute values. -/
theorem near_abs (k : ℝ) (hk : 0 < k) (w : Word) (hw : w.ordered)
    (μ : Measure (Curve × HField)) [IsProbabilityMeasure μ] (hμ : μ.map Prod.snd = (paired k w).map Prod.snd)
    (hthin : ThinTrace (μ.map Prod.fst)) (φ : Test hWin) {R : ℝ} (hR0 : 0 ≤ R) :
    ∀ᵐ c ∂μ.map Prod.fst, Tendsto (fun n : ℕ => ∑ j ∈ near φ R n c, ∫ u, |u (pouTest φ n j)| ∂μ.condKernel c) atTop (𝓝 0) := by
  classical
  have hKc : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
  obtain ⟨δ, hδ, hδK⟩ := hKc.exists_cthickening_subset_open hWin.isOpen φ.tsupport_subset
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, 4 / 2 ^ n₀ ≤ min δ 1 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < min δ 1 / 4 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n, ?_⟩
    rw [one_div_pow] at hn
    calc (4 : ℝ) / 2 ^ n = 4 * (1 / 2 ^ n) := by ring
      _ ≤ _ := by linarith
  filter_upwards [pieces_abs k hk w hw μ hμ φ hR0, thin_geom hthin (hKc.cthickening (r := δ)) hδK (b := 4 / 2 ^ n₀) (by positivity)
    (hn₀.trans (min_le_right _ _))] with c ⟨S, hS, hsq⟩ ⟨D, q, hq, hq1, hD⟩
  have hnm : ∀ m : ℕ, (4 : ℝ) / 2 ^ (m + n₀) = 4 / 2 ^ n₀ / 2 ^ m := fun m => by rw [pow_add]; field_simp
  have hle : ∀ m : ℕ, (4 : ℝ) / 2 ^ (m + n₀) ≤ δ := fun m => by
    rw [hnm]
    exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans (hn₀.trans (min_le_left _ _))
  have harea : ∀ m : ℕ, volume (nearTrace (cthickening δ (tsupport φ)) c (4 / 2 ^ (m + n₀))) ≤
      ENNReal.ofReal (|D| * (q ^ m * q ^ m)) := fun m => by
    rw [hnm]
    exact (hD m).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)))
  have hA : Tendsto (fun m : ℕ => ∑ j ∈ near φ R (m + n₀) c, ‖∫ u, |u (pouTest φ (m + n₀) j)| ∂μ.condKernel c‖ₑ) atTop (𝓝 0) := by
    have hs : Summable fun m : ℕ => (2 * |D| + S * ((m + n₀ : ℕ) + 1) ^ 3) * q ^ m := by
      refine (((summable_geometric_of_lt_one hq.le hq1).mul_left (2 * |D|)).add
        ((summable_cube (n₀ + 1) hq hq1).mul_left S)).congr fun m => ?_
      push_cast
      ring
    have hlim := ENNReal.tendsto_ofReal hs.tendsto_atTop_zero
    rw [ENNReal.ofReal_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun m => ?_
    refine near_field (n := m + n₀) _ _ (pow_pos hq m) (by positivity) (by positivity) ?_ ?_
    · refine (near_card φ R (m + n₀) c (hle m)).trans ?_
      rw [mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      exact mul_le_mul_right (harea m) _
    · refine le_trans (mul_le_mul_right ?_ _) (hsq (m + n₀))
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  refine (tendsto_add_atTop_iff_nat n₀).1 ?_
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hA
  rw [ENNReal.toReal_zero] at h1
  refine h1.congr fun m => ?_
  rw [Function.comp, ENNReal.toReal_sum fun j _ => enorm_ne_top]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toReal_enorm, Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]

end IGBlueprint.Lib.N78_Kmv
