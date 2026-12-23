import IGBlueprint.Lib.N21_2FinFarVar
import IGBlueprint.Lib.N21_2FinField
import IGBlueprint.Lib.N21_2Unique

/-! # Node 21.2: removing a small neighbourhood of zero from a test of the plane -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical ContDiff

namespace IGBlueprint.Lib.N21_2Fin

/-- A fixed test of mass one, supported far from zero. -/
theorem exists_refTest : ∃ u : PlaneTest, mass u = 1 ∧ tsupport (u : ℂ → ℝ) ⊆ points (farWin 0) := by
  obtain ⟨u, hu⟩ := exists_test_window (W := ⊤) (unitTest (farWin 0)) (fun _ _ => trivial)
  refine ⟨u, ?_, ?_⟩
  · have := mass_unitTest (V := farWin 0)
    unfold mass at this ⊢
    rw [hu]; exact this
  · rw [hu]; exact (unitTest (farWin 0)).tsupport_subset

def refTest : PlaneTest := exists_refTest.choose

theorem mass_refTest : mass refTest = 1 := exists_refTest.choose_spec.1

theorem tsupport_refTest : tsupport (refTest : ℂ → ℝ) ⊆ points (farWin 0) := exists_refTest.choose_spec.2

/-- The cut function near zero. -/
def cutBump (k : ℕ) : ContDiffBump (0 : ℂ) := ⟨((k : ℝ) + 1)⁻¹, 2 * ((k : ℝ) + 1)⁻¹, by positivity, by
  have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
  linarith⟩

theorem cutBump_one (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ ((k : ℝ) + 1)⁻¹) : cutBump k z = 1 :=
  (cutBump k).one_of_mem_closedBall (by simpa [cutBump] using hz)

theorem tendsto_cutBump {z : ℂ} (hz : z ≠ 0) : Tendsto (fun k => cutBump k z) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => 2 * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_order.1 h1).2 _ (norm_pos_iff.2 hz)] with k hk
  exact ((cutBump k).zero_of_le_dist (by simpa [cutBump] using hk.le)).symm

/-- The part of a test near zero, with its mass moved away. -/
def cutPart (φ : PlaneTest) (k : ℕ) : PlaneTest :=
  ⟨fun z => cutBump k z * φ z - (∫ w, cutBump k w * φ w) * refTest z,
    ((cutBump k).contDiff.mul φ.contDiff).sub (contDiff_const.mul refTest.contDiff),
    (φ.hasCompactSupport.mul_left).sub refTest.hasCompactSupport.mul_left, fun _ _ => trivial⟩

theorem cutPart_apply (φ : PlaneTest) (k : ℕ) (z : ℂ) :
    cutPart φ k z = cutBump k z * φ z - (∫ w, cutBump k w * φ w) * refTest z := rfl

theorem cut_integrable (φ : PlaneTest) (k : ℕ) : Integrable fun z => cutBump k z * φ z :=
  ((cutBump k).continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

theorem test_integrable {W : Window} (φ : Test W) : Integrable (φ : ℂ → ℝ) :=
  φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

theorem mass_cutPart (φ : PlaneTest) (k : ℕ) : mass (cutPart φ k) = 0 := by
  unfold mass
  simp only [cutPart_apply]
  rw [integral_sub (cut_integrable φ k) ((test_integrable refTest).const_mul _), integral_const_mul]
  have : ∫ z, refTest z = 1 := mass_refTest
  rw [this, mul_one, sub_self]

/-- The rest of the test is supported away from zero. -/
theorem cut_rest (φ : PlaneTest) (k : ℕ) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → tsupport ((φ - cutPart φ k : PlaneTest) : ℂ → ℝ) ⊆ points (farWin m) := by
  have hE : Tendsto (fun N : ℕ => 4 * Real.exp (-(N : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 4
  have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
  obtain ⟨n, hn⟩ := (((tendsto_order.1 hE).2 _ hk).and
    ((tendsto_order.1 hE).2 4 (by norm_num))).exists_forall_of_atTop
  refine ⟨n, fun m hm z hz => ?_⟩
  rw [mem_farWin]
  refine (hn m hm).1.trans_le ?_
  by_contra hlt
  push Not at hlt
  refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (lt_min hlt (hlt.trans_le (show ((k : ℝ) + 1)⁻¹ ≤ 1 from
    inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])))))] with w hw
  have hw' := lt_min_iff.1 (mem_ball_zero_iff.1 hw)
  have hu : refTest w = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := tsupport_refTest h
    rw [mem_farWin] at this
    simp only [Nat.cast_zero, neg_zero, Real.exp_zero, mul_one] at this
    linarith [hw'.2]
  show φ w - (cutBump k w * φ w - (∫ w, cutBump k w * φ w) * refTest w) = 0
  rw [cutBump_one k hw'.1.le, hu]; ring

/-- A bound for all cut parts by one test. -/
theorem cut_bound (φ : PlaneTest) : ∃ D : PlaneTest, (∀ z, 0 ≤ D z) ∧ ∀ k z, |cutPart φ k z| ≤ D z := by
  obtain ⟨R, hR⟩ := ((φ.hasCompactSupport.isCompact.union refTest.hasCompactSupport.isCompact).isBounded).subset_ball (0 : ℂ)
  have hR0 : (0 : ℝ) < max R 1 := lt_max_of_lt_right one_pos
  let β : ContDiffBump (0 : ℂ) := ⟨max R 1, max R 1 + 1, hR0, by linarith⟩
  obtain ⟨A, hA⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨B, hB⟩ := refTest.continuous.bounded_above_of_compact_support refTest.hasCompactSupport
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hI0 : 0 ≤ ∫ z, |φ z| := integral_nonneg fun _ => abs_nonneg _
  have hc0 : 0 ≤ A + (∫ z, |φ z|) * B := by positivity
  refine ⟨⟨fun z => (A + (∫ z, |φ z|) * B) * β z, contDiff_const.mul β.contDiff, β.hasCompactSupport.mul_left,
    fun _ _ => trivial⟩, fun z => mul_nonneg hc0 β.nonneg, fun k z => ?_⟩
  show |cutBump k z * φ z - (∫ w, cutBump k w * φ w) * refTest z| ≤ (A + (∫ z, |φ z|) * B) * β z
  by_cases hz : z ∈ tsupport (φ : ℂ → ℝ) ∪ tsupport (refTest : ℂ → ℝ)
  · have h1 : β z = 1 := β.one_of_mem_closedBall
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left R 1))) (hR hz))
    rw [h1, mul_one]
    have h2 : |∫ w, cutBump k w * φ w| ≤ ∫ z, |φ z| := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (test_integrable φ).abs (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutBump k).nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) (cutBump k).le_one
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (cutBump k).nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (cutBump k).le_one).trans (hA z)
    · rw [abs_mul]
      exact mul_le_mul h2 (hB z) (abs_nonneg _) hI0
  · rw [mem_union, not_or] at hz
    rw [image_eq_zero_of_notMem_tsupport hz.1, image_eq_zero_of_notMem_tsupport hz.2]
    simpa using mul_nonneg hc0 β.nonneg

theorem tendsto_cutMass (φ : PlaneTest) : Tendsto (fun k => ∫ w, cutBump k w * φ w) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := volume) (F := fun k w => cutBump k w * φ w)
    (f := fun _ => (0 : ℝ)) (fun w => |φ w|) (fun k => (cut_integrable φ k).aestronglyMeasurable)
    (test_integrable φ).abs (fun k => Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutBump k).nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) (cutBump k).le_one) (by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with z hz
      simpa using (tendsto_cutBump (show z ≠ 0 from hz)).mul_const (φ z))
  simpa using h

theorem tendsto_cutPart (φ : PlaneTest) {z : ℂ} (hz : z ≠ 0) : Tendsto (fun k => cutPart φ k z) atTop (𝓝 0) := by
  have h := ((tendsto_cutBump hz).mul_const (φ z)).sub ((tendsto_cutMass φ).mul_const (refTest z))
  rw [zero_mul, zero_mul, sub_zero] at h
  exact h

theorem cut_support (φ : PlaneTest) : ∃ R : ℝ, ∀ k, Function.support (cutPart φ k : ℂ → ℝ) ⊆ closedBall 0 R := by
  obtain ⟨D, hD0, hD⟩ := cut_bound φ
  obtain ⟨R, hR⟩ := D.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨R, fun k z hz => hR (subset_tsupport _ fun h0 => hz ?_)⟩
  have := hD k z
  rw [h0] at this
  exact abs_nonpos_iff.1 this

theorem cut_l2 (φ : PlaneTest) : Tendsto (fun k => ∫ z, cutPart φ k z ^ 2) atTop (𝓝 0) := by
  obtain ⟨D, hD0, hD⟩ := cut_bound φ
  have h := tendsto_integral_of_dominated_convergence (μ := volume) (F := fun k z => cutPart φ k z ^ 2)
    (f := fun _ => (0 : ℝ)) (fun z => D z ^ 2) (fun k => ((cutPart φ k).continuous.pow 2).aestronglyMeasurable)
    (by
      simp only [sq]
      exact (D.continuous.mul D.continuous).integrable_of_hasCompactSupport D.hasCompactSupport.mul_left)
    (fun k => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hD k z) 2) (by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with z hz
      simpa using (tendsto_cutPart φ (show z ≠ 0 from hz)).pow 2)
  simpa using h

/-- **The whole-plane variance of the cut parts goes to zero.** -/
theorem cut_planeCov (φ : PlaneTest) :
    Tendsto (fun k => planeCov (cutPart φ k) (cutPart φ k)) atTop (𝓝 0) := by
  obtain ⟨D, hD0, hD⟩ := cut_bound φ
  have hi := integrable_logCov D
  have hb : ∀ k, ∀ x : ℂ × ℂ, ‖cutPart φ k x.1 * (-Real.log ‖x.1 - x.2‖) * cutPart φ k x.2‖ ≤
      ‖D x.1 * (-Real.log ‖x.1 - x.2‖) * D x.2‖ := fun k x => by
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hD0 _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hD k _) (abs_nonneg _)) (hD k _) (abs_nonneg _)
      (mul_nonneg (hD0 _) (abs_nonneg _))
  have hm : ∀ k, Measurable fun x : ℂ × ℂ => cutPart φ k x.1 * (-Real.log ‖x.1 - x.2‖) * cutPart φ k x.2 := fun k =>
    (((cutPart φ k).continuous.measurable.comp measurable_fst).mul
      (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).neg).mul
      ((cutPart φ k).continuous.measurable.comp measurable_snd)
  have hik : ∀ k, Integrable (fun x : ℂ × ℂ => cutPart φ k x.1 * (-Real.log ‖x.1 - x.2‖) * cutPart φ k x.2)
      ((volume : Measure ℂ).prod volume) := fun k =>
    hi.norm.mono' (hm k).aestronglyMeasurable (Eventually.of_forall (hb k))
  have h := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℂ).prod volume)
    (F := fun k (x : ℂ × ℂ) => cutPart φ k x.1 * (-Real.log ‖x.1 - x.2‖) * cutPart φ k x.2)
    (f := fun _ => (0 : ℝ)) _ (fun k => (hm k).aestronglyMeasurable) hi.norm
    (fun k => Eventually.of_forall (hb k)) (by
      have h1 : ∀ᵐ x : ℂ × ℂ ∂((volume : Measure ℂ).prod volume), x.1 ≠ 0 :=
        Measure.quasiMeasurePreserving_fst.ae (compl_mem_ae_iff.2 (measure_singleton (0 : ℂ)))
      have h2 : ∀ᵐ x : ℂ × ℂ ∂((volume : Measure ℂ).prod volume), x.2 ≠ 0 :=
        Measure.quasiMeasurePreserving_snd.ae (compl_mem_ae_iff.2 (measure_singleton (0 : ℂ)))
      filter_upwards [h1, h2] with x h1 h2
      simpa using ((tendsto_cutPart φ h1).mul_const (-Real.log ‖x.1 - x.2‖)).mul (tendsto_cutPart φ h2))
  rw [integral_zero] at h
  refine h.congr fun k => ?_
  rw [integral_prod _ (hik k)]
  unfold planeCov
  refine integral_congr_ae (Eventually.of_forall fun z => integral_congr_ae (Eventually.of_forall fun w => ?_))
  show cutPart φ k z * (-Real.log ‖z - w‖) * cutPart φ k w = -Real.log ‖z - w‖ * cutPart φ k z * cutPart φ k w
  ring

end IGBlueprint.Lib.N21_2Fin
