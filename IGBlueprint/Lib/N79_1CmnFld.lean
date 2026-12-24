import IGBlueprint.Lib.N79_1CmnSee
import IGBlueprint.Lib.N79_1CmnFldEst
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N25_5BankDyadic

/-!
# Node 79.1, `FieldEdge`: a zero boundary field with a harmonic mean sees its mean at the circle

The reading of the field minus its mean by the test number `k` is centred with second moment at most `32 π² 2^{-k}` (`cov_rim`), so it tends to 0
almost surely; there are countably many modes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.QMarkov
open scoped Real Classical ENNReal

namespace IGBlueprint.Lib.N79_1Cmn

open LQGMetric QuantumZipper

variable {W : Window} {d : ℂ → ℂ}

theorem glue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  unfold expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))

theorem ringTest_le (k n : ℕ) (b : Bool) (z : ℂ) : |ringTest k n b z| ≤ 2 ^ k := by
  by_cases hz : z ∈ shell k
  · have h1 : ‖z ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (shell_lt hz).le
    have h2 : |if b then (z ^ n).im else (z ^ n).re| ≤ 1 := by
      cases b
      · exact (Complex.abs_re_le_norm _).trans h1
      · exact (Complex.abs_im_le_norm _).trans h1
    have h3 : |bump (2 ^ k * (1 - ‖z‖ ^ 2))| ≤ 1 := by
      unfold bump
      rw [abs_of_nonneg (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))]
      exact (mul_le_mul (glue_le_one _) (glue_le_one _) (expNegInvGlue.nonneg _) zero_le_one).trans_eq (one_mul 1)
    unfold ringTest
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ k)]
    calc (2 : ℝ) ^ k * |bump (2 ^ k * (1 - ‖z‖ ^ 2))| * |if b then (z ^ n).im else (z ^ n).re| ≤ 2 ^ k * 1 * 1 := by gcongr
      _ = 2 ^ k := by ring
  · rw [ringTest_zero hz, abs_zero]; positivity

/-- the width of the ring of the test number `k` in the coordinate `log z` -/
def wid (k : ℕ) : ℝ := 2 * (1 / 2) ^ k

theorem wid_tendsto : Tendsto wid atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 2
  rwa [mul_zero] at h

theorem shell_rim {k : ℕ} (hk : 3 ≤ k) : shell k ⊆ rim (wid k) := by
  intro z hz
  refine ⟨?_, shell_lt hz⟩
  set δ : ℝ := (1 / 2) ^ k with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 8 := by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hk
    calc δ ≤ (1 / 2) ^ 3 := this
      _ = 1 / 8 := by norm_num
  have e : (2 : ℝ) ^ k * δ = 1 := by rw [hδ, ← mul_pow]; norm_num
  have h1 : 1 - 2 * δ ≤ ‖z‖ ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_right hz.2 hδ0.le
    have h3 : 2 ^ k * (1 - ‖z‖ ^ 2) * δ = 1 - ‖z‖ ^ 2 := by
      calc _ = 2 ^ k * δ * (1 - ‖z‖ ^ 2) := by ring
        _ = _ := by rw [e, one_mul]
    linarith
  have h2 : Real.exp (-wid k) ^ 2 < 1 - 2 * δ := by
    have h3 : Real.exp (-wid k) ^ 2 = (Real.exp (4 * δ))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; unfold wid; push_cast; ring
    have h4 : 1 + 4 * δ ≤ Real.exp (4 * δ) := by linarith [Real.add_one_le_exp (4 * δ)]
    rw [h3]
    refine (inv_anti₀ (by positivity) h4).trans_lt ?_
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (h2.trans_le h1)

theorem rim_img (hc : Chart W d) : ∀ᶠ k in atTop, rim (wid k) ⊆ d '' points W := by
  obtain ⟨r, -, h1, h2⟩ := hc.ring
  have h3 : Tendsto (fun k => Real.exp (-wid k)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp wid_tendsto.neg
    rwa [neg_zero, Real.exp_zero] at this
  filter_upwards [h3.eventually (lt_mem_nhds h1)] with k hk z hz
  exact h2 ⟨hk.trans hz.1, hz.2⟩

/-- The variance of the pulled ring tests. -/
theorem cov_ring (hc : Chart W d) (n : ℕ) (b : Bool) : ∀ᶠ k in atTop, ∀ χ : Test W, ⇑χ = pull W d (ringTest k n b) →
    zeroGFFTestCov W χ χ ≤ 32 * π ^ 2 * (1 / 2) ^ k := by
  filter_upwards [rim_img hc, eventually_ge_atTop 3] with k h1 h2 χ hχ
  refine (cov_rim hc (by unfold wid; positivity) h1 (by positivity) (fun z hz => ringTest_zero fun h => hz (shell_rim h2 h))
    (ringTest_le k n b) hχ).trans (le_of_eq ?_)
  have e : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
  unfold wid
  calc _ = (2 ^ k * (1 / 2) ^ k) ^ 2 * (32 * π ^ 2 * (1 / 2) ^ k) := by ring
    _ = _ := by rw [e, one_pow, one_mul]

/-- **Part 3 of `CutMean`.** -/
theorem fieldEdge : FieldEdge := by
  intro W d c hc hcc
  have hcl : LocallyIntegrableOn c (points W) := (harmonic_continuousOn hcc).locallyIntegrableOn W.isOpen.measurableSet
  obtain ⟨hP, -, hX⟩ := N25_2.gff_gffLaw hc.adm hcl
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun b => ?_
  set T : ℕ → Test W := fun k => asTest W (pull W d (ringTest k n b)) with hT
  have key : ∀ᵐ h ∂gffLaw W c, Tendsto (fun k => h (T k) - ∫ z, c z * T k z) atTop (𝓝 0) := by
    refine N25_5BankDyadic.ae_tendsto_zero_of_geometric_sq (fun k => (hX.measurable (T k)).aemeasurable)
      (C := ENNReal.ofReal (32 * π ^ 2)) ENNReal.ofReal_ne_top ?_
    filter_upwards [cov_ring hc n b, good_tests hc n b] with k h1 h2
    have e : ⇑(T k) = pull W d (ringTest k n b) := asTest_coe h2.1 h2.2.1 h2.2.2
    have hm := hX.measurable (T k)
    have hL : MemLp (fun h : Fld W => id h (T k) - ∫ z, c z * T k z) 2 (gffLaw W c) :=
      (hX.gaussian.hasGaussianLaw_eval (T k)).memLp_two
    have hv : ∫ h, (id h (T k) - ∫ z, c z * T k z) ^ 2 ∂gffLaw W c = zeroGFFTestCov W (T k) (T k) := by
      rw [← variance_of_integral_eq_zero hm.aemeasurable (hX.centered (T k)), ← covariance_self hm.aemeasurable]
      exact hX.covariance_eq (T k) (T k)
    calc _ = ENNReal.ofReal (∫ h, (id h (T k) - ∫ z, c z * T k z) ^ 2 ∂gffLaw W c) :=
          (ofReal_integral_eq_lintegral_ofReal hL.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal (32 * π ^ 2 * (1 / 2) ^ k) := by
          rw [hv]; exact ENNReal.ofReal_le_ofReal (h1 (T k) e)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
          congr 2
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  filter_upwards [key] with h hh
  refine hh.congr' ?_
  filter_upwards [good_tests hc n b] with k h2
  have e : ⇑(T k) = pull W d (ringTest k n b) := asTest_coe h2.1 h2.2.1 h2.2.2
  rw [e]

end IGBlueprint.Lib.N79_1Cmn
