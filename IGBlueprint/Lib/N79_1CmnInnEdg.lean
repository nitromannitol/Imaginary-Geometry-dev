import IGBlueprint.Lib.N79_1CmnSee

/-!
# Node 79.1, `InnerEdge`: weak boundary values do not see a function with boundary values 0
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.QMarkov
open scoped Real Classical ENNReal

namespace IGBlueprint.Lib.N79_1CmnInn

open N79_1Cmn

theorem bump_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |bump x| ≤ M := by
  refine ⟨1, zero_le_one, fun x => ?_⟩
  have h : ∀ y : ℝ, 0 ≤ expNegInvGlue y ∧ expNegInvGlue y ≤ 1 := fun y => ⟨expNegInvGlue.nonneg y, by
    unfold expNegInvGlue
    split_ifs with h
    · exact zero_le_one
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))⟩
  unfold bump
  rw [abs_mul, abs_of_nonneg (h _).1, abs_of_nonneg (h _).1]
  exact (mul_le_mul (h _).2 (h _).2 (h _).1 zero_le_one).trans (one_mul 1).le

/-- The ring which carries the test number `k` has area at most `π / 2 ^ k`. -/
theorem shell_area {k : ℕ} (hk : 1 ≤ k) : (volume (shell k)).toReal ≤ π / 2 ^ k := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have h2' : (2 : ℝ) ≤ 2 ^ k := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hk
  set a : ℝ := 1 - 2 / 2 ^ k with ha
  set b : ℝ := 1 - 1 / 2 ^ k with hb
  have ha0 : 0 ≤ a := by rw [ha, sub_nonneg, div_le_one h2]; exact h2'
  have hab : a ≤ b := by rw [ha, hb]; gcongr; norm_num
  have hsub : shell k ⊆ Metric.closedBall 0 (√b) \ Metric.ball 0 (√a) := by
    intro z hz
    have h3 := hz.1
    have h4 := hz.2
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      refine Real.le_sqrt_of_sq_le ?_
      rw [hb, le_sub_comm, div_le_iff₀ h2]; linarith
    · rw [mem_ball_zero_iff, not_lt]
      refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
      rw [ha, sub_le_comm, le_div_iff₀ h2]; linarith
  have hs2 : Metric.ball (0 : ℂ) (√a) ⊆ Metric.closedBall 0 (√b) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (Real.sqrt_le_sqrt hab))
  have hv : volume (Metric.closedBall (0 : ℂ) (√b) \ Metric.ball 0 (√a)) = ENNReal.ofReal (π / 2 ^ k) := by
    rw [measure_sdiff hs2 measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne, Complex.volume_closedBall,
      Complex.volume_ball]
    have e : ∀ c : ℝ, 0 ≤ c → ENNReal.ofReal (√c) ^ 2 * (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal (c * π) := fun c hc => by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hc, ENNReal.ofReal_mul hc]
      congr 1
      rw [ENNReal.ofReal, ← NNReal.coe_real_pi, Real.toNNReal_coe]
    rw [e b (ha0.trans hab), e a ha0, ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1
    rw [ha, hb]; ring
  have := ENNReal.toReal_mono (by rw [hv]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
  rwa [hv, ENNReal.toReal_ofReal (by positivity)] at this

/-- The ring tests are bounded in `L¹`. -/
theorem ringTest_mass : ∃ B : ℝ, 0 ≤ B ∧ ∀ (k n : ℕ) (b : Bool), 1 ≤ k → ∫ z, |ringTest k n b z| ≤ B := by
  obtain ⟨M, hM, hb⟩ := bump_bound
  refine ⟨M * π, by positivity, fun k n b hk => ?_⟩
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : ∫ z, |ringTest k n b z| = ∫ z in shell k, |ringTest k n b z| :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [ringTest_zero hz, abs_zero]).symm
  have hfin : volume (shell k) < ∞ := (isCompact_shell k).measure_lt_top
  have h3 : ∀ z ∈ shell k, ‖|ringTest k n b z|‖ ≤ 2 ^ k * M := fun z hz => by
    have h4 : ‖z ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (shell_lt hz).le
    have h5 : |if b then (z ^ n).im else (z ^ n).re| ≤ 1 := by
      cases b
      · simpa using (Complex.abs_re_le_norm _).trans h4
      · simpa using (Complex.abs_im_le_norm _).trans h4
    rw [Real.norm_eq_abs, abs_abs]
    unfold ringTest
    rw [abs_mul, abs_mul, abs_of_pos h2]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hb _) h2.le) h5 (abs_nonneg _) (by positivity)).trans (mul_one _).le
  have h6 := norm_setIntegral_le_of_norm_le_const hfin h3
  rw [h1]
  refine (le_abs_self _).trans (h6.trans ?_)
  calc 2 ^ k * M * volume.real (shell k) ≤ 2 ^ k * M * (π / 2 ^ k) :=
        mul_le_mul_of_nonneg_left (shell_area hk) (by positivity)
    _ = M * π := by field_simp

variable {W U : Window} {d : ℂ → ℂ}

/-- **The weak boundary values depend only on the boundary values.** -/
theorem sees_edge (hc : Chart W d) {h : Fld U} {c c' : ℂ → ℝ} (h1 : ContinuousOn c (points W)) (h2 : ContinuousOn c' (points W))
    (hs : Sees h W d c) (he : EdgeZero W d fun z => c z - c' z) : Sees h W d c' := by
  obtain ⟨B, hB, hm⟩ := ringTest_mass
  intro n b
  have key : Tendsto (fun k : ℕ => ∫ z, (c z - c' z) * pull W d (ringTest k n b) z) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨ρ, hρ, hv⟩ := he (ε / (B + 1)) (by positivity)
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((shell_eventually hρ).and ((shell_img hc).and (eventually_ge_atTop 1)))
    refine ⟨K, fun k hk => ?_⟩
    obtain ⟨k1, k2, k3⟩ := hK k hk
    have h0 : ∀ z ∉ d '' points W, ringTest k n b z = 0 := fun z hz => ringTest_zero fun h => hz (k2 h)
    have hint : Integrable fun x => |ringTest k n b x| :=
      ((ringTest_smooth k n b).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_shell k)
          (subset_tsupport _ |>.trans (tsupport_ringTest k n b)))).abs
    rw [integral_pull hc.diff hc.inj (fun z => c z - c' z) _ h0, dist_zero_right]
    have h3 : ‖∫ x, (c (back W d x) - c' (back W d x)) * ringTest k n b x‖ ≤ ∫ x, ε / (B + 1) * |ringTest k n b x| := by
      refine norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : x ∈ shell k
      · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hx' := k2 hx
        exact (hv _ (back_mem hx') (by rw [chart_back hx']; exact (k1 hx).1)).le
      · rw [ringTest_zero hx, abs_zero, mul_zero, mul_zero]
    refine h3.trans_lt ?_
    rw [integral_const_mul]
    calc ε / (B + 1) * ∫ x, |ringTest k n b x| ≤ ε / (B + 1) * B := mul_le_mul_of_nonneg_left (hm k n b k3) (by positivity)
      _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have hsum := (hs n b).add key
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [good_tests hc n b] with k hk
  have e : ∫ z, (c z - c' z) * pull W d (ringTest k n b) z =
      (∫ z, c z * pull W d (ringTest k n b) z) - ∫ z, c' z * pull W d (ringTest k n b) z := by
    rw [← integral_sub (integrable_pair h1 hk.1.continuous hk.2.1 hk.2.2) (integrable_pair h2 hk.1.continuous hk.2.1 hk.2.2)]
    exact integral_congr_ae (Eventually.of_forall fun z => sub_mul _ _ _)
  rw [e]; ring

end IGBlueprint.Lib.N79_1CmnInn
