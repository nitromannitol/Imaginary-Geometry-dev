import IGBlueprint.Lib.N78_KmiMom
import IGBlueprint.Lib.N78_KmiFar
import IGBlueprint.Lib.N78_KmiSum
import IGBlueprint.Lib.N29_7TerminalGrowth

/-!
# Node 78.1, sub-part E0: `mean_integrable`

The conditional mean is locally integrable up to the trace. With the radial mollifier of radius `2⁻ⁿ` at `z` the
conditional mean has second moment at most `A (n + 1)` (`pair_sq_le`), and it is `M c z` if `(c, z)` is in `far 2⁻ⁿ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Kmi

open IGBlueprint IGBlueprint.E3
open IGBlueprint.Lib.N29_7.Growth (bump tsupport_bump integral_mul_bump bump_apply bump_nonneg bump_zero_of exists_base_le)

/-- Thin traces at geometric scales. -/
theorem thin_geom {ν : Measure Curve} (hthin : ThinTrace ν) {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ points hWin)
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) : ∀ᵐ c ∂ν, ∃ D q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ m : ℕ, volume (nearTrace K c (b / 2 ^ m)) ≤ ENNReal.ofReal (D * (q ^ m * q ^ m)) := by
  filter_upwards [hthin K hK hKH] with c ⟨α, C, hα, h⟩
  have hq : ∀ m : ℕ, (((1 / 2 : ℝ) ^ (α / 2)) ^ m * ((1 / 2 : ℝ) ^ (α / 2)) ^ m) = (1 / 2 ^ m) ^ α := fun m => by
    rw [← mul_pow, ← Real.rpow_add (by norm_num), add_halves, ← one_div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  refine ⟨C * b ^ α, (1 / 2 : ℝ) ^ (α / 2), by positivity, Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity), fun m => ?_⟩
  have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  refine (h (b / 2 ^ m) ⟨by positivity, (div_le_self hb.le h2).trans hb1⟩).trans (le_of_eq ?_)
  rw [hq, mul_assoc, ← Real.mul_rpow hb.le (by positivity), mul_one_div]

/-- The radial mollifier of radius `2⁻ⁿ` at a point of the half plane. -/
def bmp (n : ℕ) (z : ℂ) (h : closedBall z (1 / 2 ^ n) ⊆ points hWin) : Test hWin :=
  ⟨bump (1 / 2 ^ n) z, (bump (1 / 2 ^ n) z).contDiff, (bump (1 / 2 ^ n) z).hasCompactSupport,
    (tsupport_bump (by positivity) z).trans h⟩

theorem bmp_apply (n : ℕ) (z : ℂ) (h : closedBall z (1 / 2 ^ n) ⊆ points hWin) (x : ℂ) :
    bmp n z h x = bump (1 / 2 ^ n) z x := rfl

/-- **Second moment of the mean at a point far from the trace.** -/
theorem pair_sq_le (k : ℝ) (hk : 0 < k) (w : Word) (hw : w.ordered)
    (μ : Measure (Curve × HField)) [IsProbabilityMeasure μ] (hμ : μ.map Prod.snd = (paired k w).map Prod.snd)
    (M : Curve → ℂ → ℝ) (hM : OffMean μ M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ R → closedBall z (1 / 2 ^ n) ⊆ points hWin →
      ∫⁻ c, (far (1 / 2 ^ n)).indicator (fun p : Curve × ℂ => ‖M p.1 p.2‖ₑ ^ 2) (c, z) ∂μ.map Prod.fst ≤
        ENNReal.ofReal (A * (n + 1)) := by
  obtain ⟨A, hA, h⟩ := field_sq_le k w hR
  obtain ⟨B, hB, hbase⟩ := exists_base_le
  refine ⟨A * B ^ 2, by positivity, fun n z hz hH => ?_⟩
  have hδ : (0 : ℝ) < 1 / 2 ^ n := by positivity
  have h1 : ∀ x, |bmp n z hH x| ≤ 4 ^ n * B := fun x => by
    rw [bmp_apply, abs_of_nonneg (bump_nonneg hδ _ _), bump_apply hδ]
    have e : ((1 / 2 ^ n : ℝ) ^ 2)⁻¹ = 4 ^ n := by
      rw [one_div, inv_pow, inv_inv, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left (hbase _) (by positivity)
  have h2 : ∀ x, x ∉ ball z (2 / 2 ^ n) → bmp n z hH x = 0 := fun x hx => by
    refine bump_zero_of hδ ?_
    rw [mem_ball, not_lt, dist_eq_norm] at hx
    refine le_trans ?_ hx
    gcongr
    norm_num
  obtain ⟨h3, h4⟩ := h n (bmp n z hH) _ z hz h1 h2
  have hs : μ.map Prod.snd = w.field k := hμ.trans (N4_1.paired_snd' hk hw)
  rw [← hs] at h3 h4
  have h5 := (kernel_sq_le h3).2
  refine le_trans (lintegral_mono_ae ?_) (h5.trans (ENNReal.ofReal_le_ofReal (h4.trans (le_of_eq ?_))))
  · filter_upwards [hM.2.1, hM.2.2 (bmp n z hH)] with c hh hc
    by_cases hf : (c, z) ∈ far (1 / 2 ^ n)
    · rw [indicator_of_mem hf]
      have hsub : closedBall z (1 / 2 ^ n) ⊆ points hWin \ pt ⁻¹' c.trace := fun y hy => ⟨hH hy, far_ball hf hy⟩
      rw [hc ((tsupport_bump hδ z).trans hsub)]
      have h6 := integral_mul_bump (isOpen_off c) hh hδ hsub
      simp only [bmp_apply, h6]
      exact le_rfl
    · rw [indicator_of_notMem hf]
      exact zero_le
  · have h16 : ((4 : ℝ) ^ n) ^ 2 = 16 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow, h16]
    field_simp

/-- Integrability on one compact set. -/
theorem integrable_compact (k : ℝ) (hk : 0 < k) (w : Word) (hw : w.ordered)
    (μ : Measure (Curve × HField)) [IsProbabilityMeasure μ] (hμ : μ.map Prod.snd = (paired k w).map Prod.snd)
    (hthin : ThinTrace (μ.map Prod.fst)) (M : Curve → ℂ → ℝ) (hM : OffMean μ M) {K : Set ℂ} (hK : IsCompact K)
    (hKH : K ⊆ points hWin) : ∀ᵐ c ∂μ.map Prod.fst, IntegrableOn (M c) K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨A, hA, hp⟩ := pair_sq_le k hk w hw μ hμ M hM (abs_nonneg R)
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hWin.isOpen hKH
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, 2 / 2 ^ n₀ ≤ min δ 1 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < min δ 1 / 2 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n, ?_⟩
    rw [one_div_pow] at hn
    calc (2 : ℝ) / 2 ^ n = 2 * (1 / 2 ^ n) := by ring
      _ ≤ _ := by linarith
  have hball : ∀ m : ℕ, ∀ z ∈ K, closedBall z (1 / 2 ^ (m + n₀)) ⊆ points hWin := fun m z hz => by
    refine (closedBall_subset_closedBall ?_).trans ((closedBall_subset_cthickening hz δ).trans hδK)
    refine le_trans ?_ (hn₀.trans (min_le_left _ _))
    have : (2 : ℝ) ^ n₀ ≤ 2 ^ (m + n₀) := pow_le_pow_right₀ (by norm_num) (by omega)
    gcongr
    norm_num
  have hKf : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  let g : ℕ → Curve × ℂ → ℝ≥0∞ := fun m => (far (1 / 2 ^ (m + n₀))).indicator fun p => ‖M p.1 p.2‖ₑ ^ 2
  have hg : ∀ m, Measurable (g m) := fun m => (hM.1.enorm.pow_const 2).indicator (measurableSet_far _)
  have hgr := ae_growth (ν := μ.map Prod.fst) (F := fun m c => ∫⁻ z in K, g m (c, z)) (fun m => (hg m).lintegral_prod_right')
    (A := A * (n₀ + 1) * (volume K).toReal) (fun m => by
      rw [lintegral_lintegral_swap (f := fun c z => g m (c, z)) (hg m).aemeasurable]
      calc ∫⁻ z in K, ∫⁻ c, g m (c, z) ∂μ.map Prod.fst
          ≤ ∫⁻ _z in K, ENNReal.ofReal (A * (n₀ + 1) * (m + 1)) := by
            refine setLIntegral_mono' hK.measurableSet fun z hz => ?_
            have hz' : ‖z‖ ≤ |R| := (mem_closedBall_zero_iff.1 (hR hz)).trans (le_abs_self R)
            refine (hp (m + n₀) z hz' (hball m z hz)).trans (ENNReal.ofReal_le_ofReal ?_)
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hA
            push_cast
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) n₀)]
        _ = _ := by
            rw [setLIntegral_const, ← ENNReal.ofReal_toReal hKf, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hKf]
            congr 1; ring)
  filter_upwards [hgr, thin_geom hthin hK hKH (b := 2 / 2 ^ n₀) (by positivity) (hn₀.trans (min_le_right _ _))] with
    c ⟨S, hS, hV⟩ ⟨D, q, hq, hq1, hD⟩
  have hMc : Measurable (M c) := hM.1.comp measurable_prodMk_left
  refine ⟨hMc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lt_top_iff_ne_top]
  refine shells (D := D) (E := fun m => {z | (c, z) ∈ far (1 / 2 ^ (m + n₀))}) hMc.enorm hKf hq hq1 hS (fun m => ?_) (fun m => ?_)
  · refine le_trans (measure_mono ?_) (hD m)
    have e : (2 / 2 ^ n₀ / 2 ^ m : ℝ) = 2 * (1 / 2 ^ (m + n₀)) := by rw [pow_add]; field_simp
    rw [e]
    exact not_far_sub (by positivity) c
  · have hEm : MeasurableSet {z : ℂ | (c, z) ∈ far (1 / 2 ^ (m + n₀))} := measurable_prodMk_left (measurableSet_far _)
    refine le_trans (le_of_eq ?_) (hV m)
    rw [inter_comm, ← Measure.restrict_restrict hEm, ← lintegral_indicator hEm]
    rfl

theorem _root_.IGBlueprint.E3.mean_integrable (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (hr : w.ready)
    (μ : Measure (Curve × HField)) [IsProbabilityMeasure μ] (hμ : μ.map Prod.snd = (paired k w).map Prod.snd)
    (hthin : ThinTrace (μ.map Prod.fst)) (M : Curve → ℂ → ℝ) (hM : OffMean μ M) :
    ∀ᵐ c ∂μ.map Prod.fst, LocallyIntegrableOn (M c) (points hWin) := by
  let K : ℕ → Set ℂ := fun j => closedBall 0 j ∩ {z | 1 / ((j : ℝ) + 1) ≤ z.im}
  have hK : ∀ j, IsCompact (K j) := fun j =>
    (isCompact_closedBall (0 : ℂ) j).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKH : ∀ j, K j ⊆ points hWin := fun j z hz =>
    show 0 < z.im from lt_of_lt_of_le (by positivity) hz.2
  filter_upwards [ae_all_iff.2 fun j => integrable_compact k hk w hw μ hμ hthin M hM (hK j) (hKH j)] with c hc
  intro z hz
  have hz0 : 0 < z.im := hz
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hz0
  obtain ⟨j, hj⟩ := exists_nat_gt ‖z‖
  refine ⟨K (max i j), mem_nhdsWithin_of_mem_nhds ?_, hc _⟩
  refine inter_mem ?_ ?_
  · refine closedBall_mem_nhds_of_mem ?_
    rw [mem_ball_zero_iff]
    exact hj.trans_le (by exact_mod_cast le_max_right i j)
  · refine mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show 1 / (((max i j : ℕ) : ℝ) + 1) < z.im from ?_)) fun y (hy : _ < y.im) => hy.le
    refine lt_of_le_of_lt ?_ hi
    have : (i : ℝ) ≤ (max i j : ℕ) := by exact_mod_cast le_max_left i j
    gcongr

end IGBlueprint.Lib.N78_Kmi
