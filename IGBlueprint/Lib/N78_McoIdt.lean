import IGBlueprint.Lib.N78_McoGen
import IGBlueprint.Lib.N78_KmiId

/-!
# Node 78.1, the Markov step: a conditional mean is a function, for all tests

The argument of `N78_KmiCel`, `N78_KmiId` for a general record: if the removed sets are thin, the conditional mean `N x` is the function `m x`
also on the tests which meet the removed set (`MeanOff.identity`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mco

open IGBlueprint IGBlueprint.E3 InteractingSLE.WangWu IGBlueprint.Lib.N78_Kmi

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {k : ℝ} {w : Word} {S : X → Set ℂ} {N : X → HField} {m : X → ℂ → ℝ}

open scoped Classical in
/-- The pieces whose support meets the trace. -/
def nearS (φ : Test hWin) (R : ℝ) (n : ℕ) (A : Set ℂ) : Finset (ℤ × ℤ) :=
  (pouIdx (scaleIdx R n)).filter fun k => ∃ y ∈ tsupport (pouTest φ n k), y ∈ A

theorem nearS_cell {φ : Test hWin} {R : ℝ} {n : ℕ} {A : Set ℂ} {k : ℤ × ℤ} (hk : k ∈ nearS φ R n A) {δ : ℝ}
    (hδ : 4 / 2 ^ n ≤ δ) : pouCell n k ⊆ nearSet (cthickening δ (tsupport φ)) A (4 / 2 ^ n) := by
  classical
  obtain ⟨y, hy, hyt⟩ := (Finset.mem_filter.1 hk).2
  obtain ⟨h1, h2⟩ := tsupport_pouTest_subset φ n k hy
  intro z hz
  have hd := cell_dist hz h2
  exact ⟨mem_cthickening_of_dist_le z y δ _ h1 (hd.trans hδ), y, hyt, hd⟩

theorem nearS_card (φ : Test hWin) (R : ℝ) (n : ℕ) (A : Set ℂ) {δ : ℝ} (hδ : 4 / 2 ^ n ≤ δ) :
    ((nearS φ R n A).card : ℝ≥0∞) * ENNReal.ofReal (4 ^ n)⁻¹ ≤
      2 * volume (nearSet (cthickening δ (tsupport φ)) A (4 / 2 ^ n)) := by
  have hv : ∀ k, ENNReal.ofReal (4 ^ n)⁻¹ ≤ 2 * volume (ball (pouCentre n k) (1 / 2 / 2 ^ n)) := fun k => by
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ((1 : ℝ) / 2 / 2 ^ n) ^ 2 = (4 ^ n)⁻¹ / 4 := by
      rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num; ring
    rw [e]
    have : (0 : ℝ) < (4 ^ n)⁻¹ := by positivity
    nlinarith [Real.pi_gt_three]
  calc ((nearS φ R n A).card : ℝ≥0∞) * ENNReal.ofReal (4 ^ n)⁻¹ = ∑ _k ∈ nearS φ R n A, ENNReal.ofReal (4 ^ n)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ nearS φ R n A, 2 * volume (ball (pouCentre n k) (1 / 2 / 2 ^ n)) := Finset.sum_le_sum fun k _ => hv k
    _ = 2 * volume (⋃ k ∈ nearS φ R n A, ball (pouCentre n k) (1 / 2 / 2 ^ n)) := by
        rw [← Finset.mul_sum, measure_biUnion_finset (fun k _ j _ h => small_disj n k j h) fun k _ => measurableSet_ball]
    _ ≤ _ := by
        refine mul_le_mul_right (measure_mono (iUnion₂_subset fun k hk => ?_)) _
        refine subset_trans (fun z hz => ?_) (nearS_cell hk hδ)
        obtain ⟨h1, h2⟩ := small_ball hz
        exact ⟨by linarith, by linarith⟩

/-- **The conditional means of the pieces.** -/
theorem pieces_sqS (H : MeanOff ν k w S N m) (φ : Test hWin) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ c ∂ν, ∃ S : ℝ, 0 ≤ S ∧ ∀ n : ℕ,
      ENNReal.ofReal (4 ^ n) * ∑ j ∈ pouIdx (scaleIdx R n), ‖N c (pouTest φ n j)‖ₑ ^ 2 ≤
        ENNReal.ofReal (S * (n + 1) ^ 3) := by
  obtain ⟨A, hA, h⟩ := field_sq_le k w (R := 2 * (R + 1)) (by positivity)
  obtain ⟨B, hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hp : ∀ (n : ℕ), ∀ j ∈ pouIdx (scaleIdx R n), MemLp (fun T : HField => T (pouTest φ n j)) 2 (w.field k) ∧
      ∫ T, (T (pouTest φ n j)) ^ 2 ∂w.field k ≤ A * B ^ 2 / 16 ^ n * (n + 1) := fun n j hj => by
    refine h n _ B _ (centre_le hR hj) (fun z => ?_) fun z hz => ?_
    · rw [pouTest_apply, abs_mul]
      calc |φ z| * |pouSq n j z| ≤ B * 1 :=
            mul_le_mul (hB z) (abs_pouSq_le_one n j z) (abs_nonneg _) ((norm_nonneg _).trans (hB z))
        _ = B := mul_one B
    · rw [pouTest_apply, pouSq_eq_zero_of_notMem_ball hz, mul_zero]
  have hm : ∀ ψ : Test hWin, Measurable fun c => N c ψ := fun ψ => (LQGMetric.measurable_distOn_apply ψ).comp H.mean
  refine ae_growth (A := A * B ^ 2 * (2 * R + 3) ^ 2) (fun n => (Finset.measurable_sum _ fun j _ => (hm _).enorm.pow_const 2).const_mul _) fun n => ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => (hm _).enorm.pow_const 2),
    lintegral_finsetSum _ fun j _ => (hm _).enorm.pow_const 2]
  calc ENNReal.ofReal (4 ^ n) * ∑ j ∈ pouIdx (scaleIdx R n), ∫⁻ c, ‖N c (pouTest φ n j)‖ₑ ^ 2 ∂ν
      ≤ ENNReal.ofReal (4 ^ n) * ∑ _j ∈ pouIdx (scaleIdx R n), ENNReal.ofReal (A * B ^ 2 / 16 ^ n * (n + 1)) := by
        gcongr with j hj
        exact (H.sq _ (hp n j hj).1).trans (ENNReal.ofReal_le_ofReal (hp n j hj).2)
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

/-- The integrals of the pieces near the trace, by the integral over the cells near the trace. -/
theorem nearS_mean (φ : Test hWin) {R B : ℝ} (hR : tsupport φ ⊆ closedBall 0 R) (hB : ∀ z, ‖φ z‖ ≤ B) (n : ℕ) (A : Set ℂ)
    {m : ℂ → ℝ} (hm : Measurable m) : ∑ j ∈ nearS φ R n A, ‖∫ z, m z * pouTest φ n j z‖ₑ ≤
      ENNReal.ofReal B * ∫⁻ z in tsupport φ ∩ ⋃ j ∈ nearS φ R n A, pouCell n j, ‖m z‖ₑ := by
  classical
  have hU : MeasurableSet (tsupport φ ∩ ⋃ j ∈ nearS φ R n A, pouCell n j) :=
    (isClosed_tsupport _).measurableSet.inter
      (Finset.measurableSet_biUnion _ fun j _ => (isClosed_pouCell n j).measurableSet)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hmj : ∀ j, Measurable fun z => ‖m z * pouTest φ n j z‖ₑ := fun j =>
    (hm.mul (pouTest φ n j).continuous.measurable).enorm
  calc ∑ j ∈ nearS φ R n A, ‖∫ z, m z * pouTest φ n j z‖ₑ
      ≤ ∑ j ∈ nearS φ R n A, ∫⁻ z, ‖m z * pouTest φ n j z‖ₑ := Finset.sum_le_sum fun j _ => enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ z, ∑ j ∈ nearS φ R n A, ‖m z * pouTest φ n j z‖ₑ := (lintegral_finsetSum _ fun j _ => hmj j).symm
    _ ≤ ∫⁻ z, (tsupport φ ∩ ⋃ j ∈ nearS φ R n A, pouCell n j).indicator (fun z => ENNReal.ofReal B * ‖m z‖ₑ) z := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ tsupport φ ∩ ⋃ j ∈ nearS φ R n A, pouCell n j
        · rw [indicator_of_mem hz]
          have h1 : ∑ j ∈ nearS φ R n A, pouSq n j z ≤ 1 := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => pouSq_nonneg n j z).trans (le_of_eq ?_)
            have h2 : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
            have hzR : ‖z‖ ≤ R := by simpa using hR hz.1
            refine sum_pouSq ?_ ?_
            · rw [abs_mul, abs_of_pos h2]
              exact (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans hzR) h2.le).trans (le_scaleIdx R n)
            · rw [abs_mul, abs_of_pos h2]
              exact (mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm z).trans hzR) h2.le).trans (le_scaleIdx R n)
          calc ∑ j ∈ nearS φ R n A, ‖m z * pouTest φ n j z‖ₑ
              = ∑ j ∈ nearS φ R n A, ENNReal.ofReal (‖m z‖ * ‖φ z‖ * pouSq n j z) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← ofReal_norm, norm_mul, pouTest_apply, norm_mul, Real.norm_of_nonneg (pouSq_nonneg n j z), mul_assoc]
            _ = ENNReal.ofReal (‖m z‖ * ‖φ z‖ * ∑ j ∈ nearS φ R n A, pouSq n j z) := by
                rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (by positivity) (pouSq_nonneg n j z)]
            _ ≤ ENNReal.ofReal (B * ‖m z‖) := by
                refine ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right (by positivity) h1).trans ?_)
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
            _ = _ := by rw [ENNReal.ofReal_mul hB0, ofReal_norm]
        · rw [indicator_of_notMem hz, nonpos_iff_eq_zero]
          refine Finset.sum_eq_zero fun j hj => ?_
          have h0 : pouTest φ n j z = 0 := by
            by_contra h
            have h3 := tsupport_pouTest_subset φ n j (subset_tsupport _ h)
            exact hz ⟨h3.1, mem_iUnion₂.2 ⟨j, hj, h3.2⟩⟩
          rw [h0, mul_zero, enorm_zero]
    _ = _ := by rw [lintegral_indicator hU, lintegral_const_mul _ hm.enorm]

/-- **The mean is the function `m x`, for all tests.** -/
theorem MeanOff.identity (H : MeanOff ν k w S N m) : ∀ φ : Test hWin, ∀ᵐ x ∂ν, N x φ = ∫ z, m x z * φ z := by
  classical
  intro φ
  have hKc : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
  obtain ⟨R₀, hR₀⟩ := hKc.isBounded.subset_closedBall 0
  obtain ⟨R, hR, hR0⟩ : ∃ R, tsupport φ ⊆ closedBall 0 R ∧ 0 ≤ R :=
    ⟨|R₀|, hR₀.trans (closedBall_subset_closedBall (le_abs_self _)), abs_nonneg _⟩
  obtain ⟨B, hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨δ, hδ, hδK⟩ := hKc.exists_cthickening_subset_open hWin.isOpen φ.tsupport_subset
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, 4 / 2 ^ n₀ ≤ min δ 1 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < min δ 1 / 4 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n, ?_⟩
    rw [one_div_pow] at hn
    calc (4 : ℝ) / 2 ^ n = 4 * (1 / 2 ^ n) := by ring
      _ ≤ _ := by linarith
  have hsq := pieces_sqS H φ hR0
  filter_upwards [hsq, H.harm, H.rep, H.integrable, H.thin] with c ⟨V, hS, hsq⟩ hh hrep hint hth
  obtain ⟨D, q, hq, hq1, hD⟩ := thin_geomS hth (hKc.cthickening (r := δ)) hδK (b := 4 / 2 ^ n₀) (by positivity) (hn₀.trans (min_le_right _ _))
  have hMc : Measurable (m c) := H.fct.comp measurable_prodMk_left
  have hMK : IntegrableOn (m c) (tsupport φ) := hint.integrableOn_compact_subset φ.tsupport_subset hKc
  have hMj : ∀ (n : ℕ) (j : ℤ × ℤ), Integrable fun z => m c z * pouTest φ n j z := fun n j => by
    have h1 : IntegrableOn (fun z => m c z * pouTest φ n j z) (tsupport φ) :=
      hMK.mul_continuousOn (pouTest φ n j).continuous.continuousOn hKc
    refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h1
    exact (tsupport_pouTest_subset φ n j (subset_tsupport _ (right_ne_zero_of_mul hz))).1
  -- the difference of the two sides is carried by the pieces near the trace
  have hdiff : ∀ n, N c φ - ∫ z, m c z * φ z =
      ∑ j ∈ nearS φ R n (S c), N c (pouTest φ n j) - ∑ j ∈ nearS φ R n (S c), ∫ z, m c z * pouTest φ n j z := by
    intro n
    have hsum : ∑ j ∈ pouIdx (scaleIdx R n), pouTest φ n j = φ := sum_pouTest hR (le_scaleIdx R n)
    have e1 : N c φ = ∑ j ∈ pouIdx (scaleIdx R n), N c (pouTest φ n j) := by
      rw [← map_sum (N c), hsum]
    have e2 : ∫ z, m c z * φ z = ∑ j ∈ pouIdx (scaleIdx R n), ∫ z, m c z * pouTest φ n j z := by
      rw [← integral_finsetSum _ fun j _ => hMj n j]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show m c z * φ z = ∑ j ∈ pouIdx (scaleIdx R n), m c z * pouTest φ n j z
      rw [← Finset.mul_sum, ← testOn_sum_apply, hsum]
    rw [e1, e2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjn => ?_).symm
    refine sub_eq_zero.2 (hrep _ fun y hy => ?_)
    exact ⟨(pouTest φ n j).tsupport_subset hy, fun ht => hjn (Finset.mem_filter.2 ⟨hj, y, hy, ht⟩)⟩
  have hnm : ∀ l : ℕ, (4 : ℝ) / 2 ^ (l + n₀) = 4 / 2 ^ n₀ / 2 ^ l := fun l => by rw [pow_add]; field_simp
  have hle : ∀ l : ℕ, (4 : ℝ) / 2 ^ (l + n₀) ≤ δ := fun l => by
    rw [hnm]
    exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans (hn₀.trans (min_le_left _ _))
  have harea : ∀ l : ℕ, volume (nearSet (cthickening δ (tsupport φ)) (S c) (4 / 2 ^ (l + n₀))) ≤
      ENNReal.ofReal (|D| * (q ^ l * q ^ l)) := fun l => by
    rw [hnm]
    exact (hD l).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)))
  -- the conditional means near the trace
  have hA : Tendsto (fun l : ℕ => ∑ j ∈ nearS φ R (l + n₀) (S c), ‖N c (pouTest φ (l + n₀) j)‖ₑ) atTop (𝓝 0) := by
    have hs : Summable fun l : ℕ => (2 * |D| + V * ((l + n₀ : ℕ) + 1) ^ 3) * q ^ l := by
      refine (((summable_geometric_of_lt_one hq.le hq1).mul_left (2 * |D|)).add
        ((summable_cube (n₀ + 1) hq hq1).mul_left V)).congr fun l => ?_
      push_cast
      ring
    have hlim := ENNReal.tendsto_ofReal hs.tendsto_atTop_zero
    rw [ENNReal.ofReal_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) fun l => ?_
    refine near_field (n := l + n₀) _ _ (pow_pos hq l) (by positivity) (by positivity) ?_ ?_
    · refine (nearS_card φ R (l + n₀) (S c) (hle l)).trans ?_
      rw [mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      exact mul_le_mul_right (harea l) _
    · refine le_trans (mul_le_mul_right ?_ _) (hsq (l + n₀))
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  -- the integrals near the trace
  have hC : Tendsto (fun l : ℕ => ∑ j ∈ nearS φ R (l + n₀) (S c), ‖∫ z, m c z * pouTest φ (l + n₀) j z‖ₑ) atTop (𝓝 0) := by
    have hvol : Tendsto (fun l : ℕ => (volume.restrict (tsupport φ)) (⋃ j ∈ nearS φ R (l + n₀) (S c), pouCell (l + n₀) j)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun l : ℕ => ENNReal.ofReal (|D| * (q ^ l * q ^ l))) atTop (𝓝 0) := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
        simpa using ENNReal.tendsto_ofReal ((h.mul h).const_mul |D|)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) fun l => ?_
      exact (Measure.restrict_apply_le _ _).trans ((measure_mono (iUnion₂_subset fun j hj => nearS_cell hj (hle l))).trans (harea l))
    have h2 := tendsto_setLIntegral_zero (μ := volume.restrict (tsupport φ)) (f := fun z => ‖m c z‖ₑ)
      (hasFiniteIntegral_iff_enorm.1 hMK.2).ne hvol
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) h2 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le) fun l => ?_
    refine (nearS_mean φ hR hB (l + n₀) (S c) hMc).trans (le_of_eq ?_)
    rw [Measure.restrict_restrict (Finset.measurableSet_biUnion _ fun j _ => (isClosed_pouCell _ j).measurableSet), inter_comm]
  have hz : ‖N c φ - ∫ z, m c z * φ z‖ₑ = 0 := by
    have h0 := hA.add hC
    rw [add_zero] at h0
    refine le_antisymm (ge_of_tendsto' h0 fun l => ?_) bot_le
    rw [hdiff (l + n₀)]
    exact (enorm_sub_le).trans (add_le_add (enorm_sum_le _ _) (enorm_sum_le _ _))
  exact sub_eq_zero.1 (enorm_eq_zero.1 hz)

end IGBlueprint.Lib.N78_Mco
