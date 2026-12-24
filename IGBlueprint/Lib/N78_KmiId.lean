import IGBlueprint.Lib.N78_KmiInt
import IGBlueprint.Lib.N78_KmiCel

/-!
# Node 78.1, sub-part E0: `mean_identity`

The identity for tests which meet the trace. Cut the test into its pieces at scale `n`. The pieces off the trace satisfy the
identity (`OffMean`). For the pieces near the trace both sides tend to zero: the conditional means by `near_card` and
`pieces_sq` (`near_field`), the integrals since the cells near the trace have areas tending to zero (`near_mean`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Kmi

open IGBlueprint IGBlueprint.E3 InteractingSLE.WangWu

/-- The pieces near the trace: the sum of numbers whose squares sum to little. -/
theorem near_field {ι : Type*} (N : Finset ι) (F : ι → ℝ≥0∞) {n : ℕ} {t D Z : ℝ} (ht : 0 < t) (hD : 0 ≤ D) (hZ : 0 ≤ Z)
    (h1 : (N.card : ℝ≥0∞) * ENNReal.ofReal (4 ^ n)⁻¹ ≤ ENNReal.ofReal (D * (t * t)))
    (h2 : ENNReal.ofReal (4 ^ n) * ∑ j ∈ N, F j ^ 2 ≤ ENNReal.ofReal Z) :
    ∑ j ∈ N, F j ≤ ENNReal.ofReal ((D + Z) * t) := by
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have hw : 0 < (4 ^ n)⁻¹ * t⁻¹ := by positivity
  have hw0 : ENNReal.ofReal ((4 ^ n)⁻¹ * t⁻¹) ≠ 0 := (ENNReal.ofReal_pos.2 hw).ne'
  calc ∑ j ∈ N, F j
      ≤ ∑ j ∈ N, (ENNReal.ofReal ((4 ^ n)⁻¹ * t⁻¹) + (ENNReal.ofReal ((4 ^ n)⁻¹ * t⁻¹))⁻¹ * F j ^ 2) :=
        Finset.sum_le_sum fun j _ => amgm _ hw0 ENNReal.ofReal_ne_top
    _ = (N.card : ℝ≥0∞) * ENNReal.ofReal (4 ^ n)⁻¹ * ENNReal.ofReal t⁻¹ +
          ENNReal.ofReal t * (ENNReal.ofReal (4 ^ n) * ∑ j ∈ N, F j ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← ENNReal.ofReal_inv_of_pos hw,
          mul_inv, inv_inv, inv_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h4.le]
        ring
    _ ≤ ENNReal.ofReal (D * (t * t)) * ENNReal.ofReal t⁻¹ + ENNReal.ofReal t * ENNReal.ofReal Z := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp

/-- The integrals of the pieces near the trace, by the integral over the cells near the trace. -/
theorem near_mean (φ : Test hWin) {R B : ℝ} (hR : tsupport φ ⊆ closedBall 0 R) (hB : ∀ z, ‖φ z‖ ≤ B) (n : ℕ) (c : Curve)
    {m : ℂ → ℝ} (hm : Measurable m) : ∑ j ∈ near φ R n c, ‖∫ z, m z * pouTest φ n j z‖ₑ ≤
      ENNReal.ofReal B * ∫⁻ z in tsupport φ ∩ ⋃ j ∈ near φ R n c, pouCell n j, ‖m z‖ₑ := by
  classical
  have hU : MeasurableSet (tsupport φ ∩ ⋃ j ∈ near φ R n c, pouCell n j) :=
    (isClosed_tsupport _).measurableSet.inter
      (Finset.measurableSet_biUnion _ fun j _ => (isClosed_pouCell n j).measurableSet)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hmj : ∀ j, Measurable fun z => ‖m z * pouTest φ n j z‖ₑ := fun j =>
    (hm.mul (pouTest φ n j).continuous.measurable).enorm
  calc ∑ j ∈ near φ R n c, ‖∫ z, m z * pouTest φ n j z‖ₑ
      ≤ ∑ j ∈ near φ R n c, ∫⁻ z, ‖m z * pouTest φ n j z‖ₑ := Finset.sum_le_sum fun j _ => enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ z, ∑ j ∈ near φ R n c, ‖m z * pouTest φ n j z‖ₑ := (lintegral_finsetSum _ fun j _ => hmj j).symm
    _ ≤ ∫⁻ z, (tsupport φ ∩ ⋃ j ∈ near φ R n c, pouCell n j).indicator (fun z => ENNReal.ofReal B * ‖m z‖ₑ) z := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ tsupport φ ∩ ⋃ j ∈ near φ R n c, pouCell n j
        · rw [indicator_of_mem hz]
          have h1 : ∑ j ∈ near φ R n c, pouSq n j z ≤ 1 := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => pouSq_nonneg n j z).trans (le_of_eq ?_)
            have h2 : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
            have hzR : ‖z‖ ≤ R := by simpa using hR hz.1
            refine sum_pouSq ?_ ?_
            · rw [abs_mul, abs_of_pos h2]
              exact (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans hzR) h2.le).trans (le_scaleIdx R n)
            · rw [abs_mul, abs_of_pos h2]
              exact (mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm z).trans hzR) h2.le).trans (le_scaleIdx R n)
          calc ∑ j ∈ near φ R n c, ‖m z * pouTest φ n j z‖ₑ
              = ∑ j ∈ near φ R n c, ENNReal.ofReal (‖m z‖ * ‖φ z‖ * pouSq n j z) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← ofReal_norm, norm_mul, pouTest_apply, norm_mul, Real.norm_of_nonneg (pouSq_nonneg n j z), mul_assoc]
            _ = ENNReal.ofReal (‖m z‖ * ‖φ z‖ * ∑ j ∈ near φ R n c, pouSq n j z) := by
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

theorem _root_.IGBlueprint.E3.mean_identity (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (hr : w.ready)
    (μ : Measure (Curve × HField)) [IsProbabilityMeasure μ] (hμ : μ.map Prod.snd = (paired k w).map Prod.snd)
    (hthin : ThinTrace (μ.map Prod.fst)) (M : Curve → ℂ → ℝ) (hM : OffMean μ M)
    (hint : ∀ᵐ c ∂μ.map Prod.fst, LocallyIntegrableOn (M c) (points hWin)) :
    ∀ φ : Test hWin, ∀ᵐ c ∂μ.map Prod.fst, ∫ u, u φ ∂μ.condKernel c = ∫ z, M c z * φ z := by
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
  obtain ⟨hi, hsq⟩ := pieces_sq k hk w hw μ hμ φ hR0
  have hoff : ∀ᵐ c ∂μ.map Prod.fst, ∀ (n : ℕ) (j : ℤ × ℤ), tsupport (pouTest φ n j) ⊆ points hWin \ pt ⁻¹' c.trace →
      ∫ u, u (pouTest φ n j) ∂μ.condKernel c = ∫ z, M c z * pouTest φ n j z :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun j => hM.2.2 _
  filter_upwards [hi, hsq, hoff, hint, thin_geom hthin (hKc.cthickening (r := δ)) hδK (b := 4 / 2 ^ n₀) (by positivity)
    (hn₀.trans (min_le_right _ _))] with c hi ⟨S, hS, hsq⟩ hoff hint ⟨D, q, hq, hq1, hD⟩
  have hMc : Measurable (M c) := hM.1.comp measurable_prodMk_left
  have hMK : IntegrableOn (M c) (tsupport φ) := hint.integrableOn_compact_subset φ.tsupport_subset hKc
  have hMj : ∀ (n : ℕ) (j : ℤ × ℤ), Integrable fun z => M c z * pouTest φ n j z := fun n j => by
    have h1 : IntegrableOn (fun z => M c z * pouTest φ n j z) (tsupport φ) :=
      hMK.mul_continuousOn (pouTest φ n j).continuous.continuousOn hKc
    refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h1
    exact (tsupport_pouTest_subset φ n j (subset_tsupport _ (right_ne_zero_of_mul hz))).1
  -- the difference of the two sides is carried by the pieces near the trace
  have hdiff : ∀ n, ∫ u, u φ ∂μ.condKernel c - ∫ z, M c z * φ z =
      ∑ j ∈ near φ R n c, ∫ u, u (pouTest φ n j) ∂μ.condKernel c - ∑ j ∈ near φ R n c, ∫ z, M c z * pouTest φ n j z := by
    intro n
    have hsum : ∑ j ∈ pouIdx (scaleIdx R n), pouTest φ n j = φ := sum_pouTest hR (le_scaleIdx R n)
    have e1 : ∫ u, u φ ∂μ.condKernel c = ∑ j ∈ pouIdx (scaleIdx R n), ∫ u, u (pouTest φ n j) ∂μ.condKernel c := by
      rw [← integral_finsetSum _ (hi n)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      show u φ = ∑ j ∈ pouIdx (scaleIdx R n), u (pouTest φ n j)
      rw [← map_sum, hsum]
    have e2 : ∫ z, M c z * φ z = ∑ j ∈ pouIdx (scaleIdx R n), ∫ z, M c z * pouTest φ n j z := by
      rw [← integral_finsetSum _ fun j _ => hMj n j]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show M c z * φ z = ∑ j ∈ pouIdx (scaleIdx R n), M c z * pouTest φ n j z
      rw [← Finset.mul_sum, ← testOn_sum_apply, hsum]
    rw [e1, e2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjn => ?_).symm
    rw [hoff n j, sub_self]
    intro y hy
    exact ⟨(pouTest φ n j).tsupport_subset hy, fun ht => hjn (Finset.mem_filter.2 ⟨hj, y, hy, ht⟩)⟩
  have hnm : ∀ m : ℕ, (4 : ℝ) / 2 ^ (m + n₀) = 4 / 2 ^ n₀ / 2 ^ m := fun m => by rw [pow_add]; field_simp
  have hle : ∀ m : ℕ, (4 : ℝ) / 2 ^ (m + n₀) ≤ δ := fun m => by
    rw [hnm]
    exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans (hn₀.trans (min_le_left _ _))
  have harea : ∀ m : ℕ, volume (nearTrace (cthickening δ (tsupport φ)) c (4 / 2 ^ (m + n₀))) ≤
      ENNReal.ofReal (|D| * (q ^ m * q ^ m)) := fun m => by
    rw [hnm]
    exact (hD m).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)))
  -- the conditional means near the trace
  have hA : Tendsto (fun m : ℕ => ∑ j ∈ near φ R (m + n₀) c, ‖∫ u, u (pouTest φ (m + n₀) j) ∂μ.condKernel c‖ₑ) atTop (𝓝 0) := by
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
  -- the integrals near the trace
  have hC : Tendsto (fun m : ℕ => ∑ j ∈ near φ R (m + n₀) c, ‖∫ z, M c z * pouTest φ (m + n₀) j z‖ₑ) atTop (𝓝 0) := by
    have hvol : Tendsto (fun m : ℕ => (volume.restrict (tsupport φ)) (⋃ j ∈ near φ R (m + n₀) c, pouCell (m + n₀) j)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => ENNReal.ofReal (|D| * (q ^ m * q ^ m))) atTop (𝓝 0) := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
        simpa using ENNReal.tendsto_ofReal ((h.mul h).const_mul |D|)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) fun m => ?_
      exact (Measure.restrict_apply_le _ _).trans ((measure_mono (iUnion₂_subset fun j hj => near_cell hj (hle m))).trans (harea m))
    have h2 := tendsto_setLIntegral_zero (μ := volume.restrict (tsupport φ)) (f := fun z => ‖M c z‖ₑ)
      (hasFiniteIntegral_iff_enorm.1 hMK.2).ne hvol
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) h2 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le) fun m => ?_
    refine (near_mean φ hR hB (m + n₀) c hMc).trans (le_of_eq ?_)
    rw [Measure.restrict_restrict (Finset.measurableSet_biUnion _ fun j _ => (isClosed_pouCell _ j).measurableSet), inter_comm]
  have hz : ‖∫ u, u φ ∂μ.condKernel c - ∫ z, M c z * φ z‖ₑ = 0 := by
    have h0 := hA.add hC
    rw [add_zero] at h0
    refine le_antisymm (ge_of_tendsto' h0 fun m => ?_) bot_le
    rw [hdiff (m + n₀)]
    exact (enorm_sub_le).trans (add_le_add (enorm_sum_le _ _) (enorm_sum_le _ _))
  exact sub_eq_zero.1 (enorm_eq_zero.1 hz)

end IGBlueprint.Lib.N78_Kmi
