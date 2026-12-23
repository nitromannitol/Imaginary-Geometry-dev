import IGBlueprint.Lib.N21_3FinChar
import Mathlib.Analysis.Calculus.BumpFunction.Basic

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex ProbabilityTheory Metric
open scoped Real

/-! # Node 21.3: replacing a test by a test off the origin

A test `f` is the limit, in the variance of the free field and with the same mass, of tests which
vanish near the origin. Hence the pairing of a field character with a bounded function of the ray
is determined by the characters of tests off the origin. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_2Fin

/-- The cutoff near the origin. -/
def cutB (n : ℕ) : ContDiffBump (0 : ℂ) := ⟨1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1), by positivity, by gcongr; norm_num⟩

/-- The test near the origin. -/
def nearT (f : PlaneTest) (n : ℕ) : PlaneTest where
  toFun z := cutB n z * f z
  contDiff' := (cutB n).contDiff.mul f.contDiff
  hasCompactSupport' := f.hasCompactSupport.mul_left
  tsupport_subset' := fun _ _ => trivial

/-- The part to remove, of mass zero. -/
def remT (f ψ : PlaneTest) (n : ℕ) : PlaneTest := (1 : ℝ) • nearT f n + (-mass (nearT f n)) • ψ

theorem remT_apply (f ψ : PlaneTest) (n : ℕ) (z : ℂ) :
    remT f ψ n z = cutB n z * f z - mass (nearT f n) * ψ z := by
  show 1 * (cutB n z * f z) + (-mass (nearT f n)) * ψ z = _
  ring

theorem mass_remT (f : PlaneTest) {ψ : PlaneTest} (hψ : mass ψ = 1) (n : ℕ) :
    mass (remT f ψ n) = 0 := by unfold remT; rw [mass_lin, hψ]; ring

theorem cutB_le (n : ℕ) (z : ℂ) : |cutB n z| ≤ 1 := by
  rw [abs_of_nonneg (cutB n).nonneg]; exact (cutB n).le_one

theorem cutB_tendsto {z : ℂ} (hz : z ≠ 0) : ∀ᶠ n in atTop, cutB n z = 0 := by
  have h : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa [div_eq_mul_inv] using this
  filter_upwards [h.eventually (gt_mem_nhds (norm_pos_iff.2 hz))] with n hn
  refine (cutB n).zero_of_le_dist ?_
  rw [dist_zero_right]; exact hn.le

/-- The test off the origin. -/
def offT (f ψ : PlaneTest) (n : ℕ) : PlaneTest := (1 : ℝ) • f + (-1 : ℝ) • remT f ψ n

theorem offT_off (f : PlaneTest) {ψ : PlaneTest} {ρ : ℝ} (hρ : 0 < ρ) (hψ : OffZero ρ ψ) (n : ℕ) :
    ∃ δ, 0 < δ ∧ OffZero δ (offT f ψ n) := by
  set δ := min ρ (1 / ((n : ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := lt_min hρ (by positivity)
  refine ⟨δ / 2, by positivity, fun z hz => ?_⟩
  by_contra hc
  refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
  have hzδ : ‖z‖ < δ := by linarith [not_lt.1 hc]
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hzδ] with w hw
  have hw' : ‖w‖ < δ := hw
  have h1 : cutB n w = 1 := (cutB n).one_of_mem_closedBall (by
    rw [mem_closedBall, dist_zero_right]; exact (hw'.trans_le (min_le_right _ _)).le)
  have h2 : ψ w = 0 := by
    by_contra h
    have := hψ w (subset_tsupport _ h)
    linarith [hw'.trans_le (min_le_left _ _)]
  show 1 * f w + (-1) * remT f ψ n w = 0
  rw [remT_apply, h1, h2]; ring

theorem mass_offT (f : PlaneTest) {ψ : PlaneTest} (hψ : mass ψ = 1) (n : ℕ) :
    mass (offT f ψ n) = mass f := by unfold offT; rw [mass_lin, mass_remT f hψ]; ring

theorem test_int (f : PlaneTest) : Integrable (f : ℂ → ℝ) :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

theorem mass_nearT_tendsto (f : PlaneTest) : Tendsto (fun n => mass (nearT f n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∫ z, cutB n z * f z) atTop (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |f z|)
      (fun n => (nearT f n).continuous.aestronglyMeasurable) (test_int f).abs
      (fun n => .of_forall fun z => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (cutB_le n z)
    · have h0 : ∀ᵐ z : ℂ, z ≠ 0 := by
        simp [ae_iff]
      filter_upwards [h0] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutB_tendsto hz] with n hn
      rw [hn, zero_mul]
  rw [integral_zero] at h
  exact h

/-- A common majorant which is a test. -/
theorem exists_major (f ψ : PlaneTest) : ∃ H : PlaneTest, ∀ n z, |remT f ψ n z| ≤ H z := by
  obtain ⟨A, hA⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  obtain ⟨B, hB⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  obtain ⟨R₁, h1⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨R₂, h2⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R := max 1 (max R₁ R₂) with hR
  have hR0 : 0 < R := lt_max_of_lt_left one_pos
  let β : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR0, by linarith⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set I := ∫ z, |f z| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have hmass : ∀ n, |mass (nearT f n)| ≤ I := fun n => by
    refine norm_integral_le_of_norm_le (f := fun z => cutB n z * f z) (test_int f).abs
      (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (cutB_le n z)
  refine ⟨⟨fun z => (A + I * B) * β z, contDiff_const.mul β.contDiff, β.hasCompactSupport.mul_left,
    fun _ _ => trivial⟩, fun n z => ?_⟩
  show |remT f ψ n z| ≤ (A + I * B) * β z
  rw [remT_apply]
  by_cases hz : z ∈ closedBall (0 : ℂ) R
  · rw [β.one_of_mem_closedBall hz, mul_one]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (cutB_le n z)).trans (hA z)
    · rw [abs_mul]
      exact mul_le_mul (hmass n) (hB z) (abs_nonneg _) hI0
  · have hf : f z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz
      (closedBall_subset_closedBall ((le_max_left _ _).trans (le_max_right _ _)) (h1 h))
    have hψ : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz
      (closedBall_subset_closedBall ((le_max_right _ _).trans (le_max_right _ _)) (h2 h))
    rw [hf, hψ, mul_zero, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg (add_nonneg hA0 (mul_nonneg hI0 hB0)) β.nonneg

/-- **The variance of the removed part tends to zero.** -/
theorem planeCov_remT (f ψ : PlaneTest) :
    Tendsto (fun n => planeCov (remT f ψ n) (remT f ψ n)) atTop (𝓝 0) := by
  obtain ⟨H, hH⟩ := exists_major f ψ
  have e : ∀ d : PlaneTest, planeCov d d =
      ∫ q : ℂ × ℂ, d q.1 * (-Real.log ‖q.1 - q.2‖) * d q.2 ∂((volume : Measure ℂ).prod volume) := by
    intro d
    rw [integral_prod _ (integrable_logCov d)]
    unfold planeCov
    exact integral_congr_ae (.of_forall fun z => integral_congr_ae (.of_forall fun w => by
      beta_reduce; ring))
  simp only [e]
  have h0 : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
  have hpt : ∀ z : ℂ, z ≠ 0 → Tendsto (fun n => remT f ψ n z) atTop (𝓝 0) := fun z hz => by
    have h1 : Tendsto (fun n => 0 - mass (nearT f n) * ψ z) atTop (𝓝 0) := by
      simpa using ((mass_nearT_tendsto f).mul_const (ψ z)).const_sub 0
    refine h1.congr' ?_
    filter_upwards [cutB_tendsto hz] with n hn
    rw [remT_apply, hn, zero_mul]
  have h : Tendsto (fun n => ∫ q : ℂ × ℂ, remT f ψ n q.1 * (-Real.log ‖q.1 - q.2‖) * remT f ψ n q.2
      ∂((volume : Measure ℂ).prod volume)) atTop
      (𝓝 (∫ _ : ℂ × ℂ, (0 : ℝ) ∂((volume : Measure ℂ).prod volume))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun q => ‖H q.1 * (-Real.log ‖q.1 - q.2‖) * H q.2‖)
      (fun n => (integrable_logCov (remT f ψ n)).aestronglyMeasurable) (integrable_logCov H).norm
      (fun n => .of_forall fun q => ?_) ?_
    · have a1 := (hH n q.1).trans (le_abs_self _)
      have a2 := (hH n q.2).trans (le_abs_self _)
      simp only [norm_mul, Real.norm_eq_abs]
      gcongr
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0,
        Measure.quasiMeasurePreserving_snd.ae h0] with q h1 h2
      simpa using ((hpt q.1 h1).mul_const (-Real.log ‖q.1 - q.2‖)).mul (hpt q.2 h2)
  simpa using h

end IGBlueprint.Lib.N21_3Fin
