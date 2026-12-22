import IGBlueprint.Lib.N21_3FinFarMean
import IGBlueprint.Lib.N21_2FinGreen
import IGBlueprint.Lib.N21_1DiskGlobalCov

/-! # Node 21.3: the variance outside a small hull

`far_green`: for a test `φ` supported in `|z| ≥ ρ`, the Green covariance of the complement of the
hull at the time `s` is `farVar φ s + O(e^s)`, uniformly over the generated rays.

This is a copy of `N21_2FinFarVar` with lower imports: that file imports the statement file of node 21.3
(through `CompactExits`), which a provider of node 21.3 must not do. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_3Fin

open N21_3 N21_2Fin SupercriticalConformalCovariance QuantumZipper.K3

theorem ae_ne_pair : ∀ᵐ p : ℂ × ℂ ∂((volume : Measure ℂ).prod volume), p.1 ≠ p.2 := by
  have hm : MeasurableSet {p : ℂ × ℂ | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  refine (Measure.ae_prod_iff_ae_ae hm).2 (Eventually.of_forall fun x => ?_)
  have := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure ℂ)) x)
  filter_upwards [this] with y hy h using hy h.symm

/-- Two kernels which are close on the support give close quadratic forms. -/
theorem kernel_compare {φ : ℂ → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {a k : ℂ → ℂ → ℝ} (ha : Measurable (Function.uncurry a)) (hk : Measurable (Function.uncurry k))
    (hki : Integrable (fun p : ℂ × ℂ => φ p.1 * φ p.2 * k p.1 p.2)
      ((volume : Measure ℂ).prod volume)) {ε : ℝ}
    (h : ∀ z z', φ z ≠ 0 → φ z' ≠ 0 → z ≠ z' → |a z z' - k z z'| ≤ ε) :
    |(∫ z, φ z * ∫ z', φ z' * a z z') -
      ∫ p : ℂ × ℂ, φ p.1 * φ p.2 * k p.1 p.2 ∂((volume : Measure ℂ).prod volume)| ≤
      ε * (∫ z, |φ z|) ^ 2 := by
  have hi : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  have hmφ : Measurable fun p : ℂ × ℂ => φ p.1 * φ p.2 :=
    (hφ.measurable.comp measurable_fst).mul (hφ.measurable.comp measurable_snd)
  have hbound : ∀ᵐ p : ℂ × ℂ ∂((volume : Measure ℂ).prod volume),
      ‖φ p.1 * φ p.2 * (a p.1 p.2 - k p.1 p.2)‖ ≤ ε * (|φ p.1| * |φ p.2|) := by
    filter_upwards [ae_ne_pair] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases h1 : φ p.1 = 0
    · simp [h1]
    by_cases h2 : φ p.2 = 0
    · simp [h2]
    calc _ ≤ |φ p.1| * |φ p.2| * ε :=
          mul_le_mul_of_nonneg_left (h _ _ h1 h2 hp) (by positivity)
      _ = _ := by ring
  have hbi : Integrable (fun p : ℂ × ℂ => ε * (|φ p.1| * |φ p.2|)) ((volume : Measure ℂ).prod volume) :=
    (hi.abs.mul_prod hi.abs).const_mul ε
  have hE : Integrable (fun p : ℂ × ℂ => φ p.1 * φ p.2 * (a p.1 p.2 - k p.1 p.2))
      ((volume : Measure ℂ).prod volume) :=
    hbi.mono' (hmφ.mul (ha.sub hk)).aestronglyMeasurable hbound
  have hA : Integrable (fun p : ℂ × ℂ => φ p.1 * (φ p.2 * a p.1 p.2))
      ((volume : Measure ℂ).prod volume) :=
    (hE.add hki).congr (Eventually.of_forall fun p => by
      show φ p.1 * φ p.2 * (a p.1 p.2 - k p.1 p.2) + φ p.1 * φ p.2 * k p.1 p.2 = _
      ring)
  have e1 : (∫ z, φ z * ∫ z', φ z' * a z z') =
      ∫ p : ℂ × ℂ, φ p.1 * (φ p.2 * a p.1 p.2) ∂((volume : Measure ℂ).prod volume) := by
    rw [integral_prod _ hA]
    exact integral_congr_ae (Eventually.of_forall fun z => (integral_const_mul _ _).symm)
  rw [e1, ← integral_sub hA hki]
  have e2 : (∫ p : ℂ × ℂ, ε * (|φ p.1| * |φ p.2|) ∂((volume : Measure ℂ).prod volume)) = ε * (∫ z, |φ z|) ^ 2 := by
    rw [integral_const_mul, sq]
    congr 1
    exact integral_prod_mul (fun z => |φ z|) (fun z => |φ z|)
  rw [← e2, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hbi (hbound.mono fun p hp => ?_)
  refine le_trans (le_of_eq ?_) hp
  congr 1; ring

theorem measurable_discG : Measurable (Function.uncurry (discG 0 1)) := by
  unfold discG Function.uncurry
  have h : Measurable fun p : ℂ × ℂ => (starRingEnd ℂ) p.2 := Complex.continuous_conj.measurable.comp measurable_snd
  exact (((measurable_const.sub ((measurable_fst.sub_const _).mul (h.sub_const _))).norm.log).sub_const _).sub
    (measurable_fst.sub measurable_snd).norm.log

theorem measurable_farKer (s : ℝ) : Measurable (Function.uncurry (farKer s)) := by
  unfold farKer Function.uncurry
  exact ((((measurable_fst.sub measurable_snd).norm.log.neg).add measurable_fst.norm.log).add
    measurable_snd.norm.log).sub_const s

/-- The limit form of the variance. -/
def farVar {W : Window} (φ : Test W) (s : ℝ) : ℝ :=
  LQGMetric.logCov φ φ + 2 * mass φ * (∫ z, Real.log ‖z‖ * φ z) - s * mass φ ^ 2

section Test

variable {W : Window} (φ : Test W)

theorem integrable_logCov : Integrable (fun p : ℂ × ℂ => φ p.1 * (-Real.log ‖p.1 - p.2‖) * φ p.2)
    ((volume : Measure ℂ).prod volume) := by
  obtain ⟨L, hL⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : ℂ)
  have hsub : tsupport (φ : ℂ → ℝ) ⊆ ball (0 : ℂ) (max L 1) :=
    hL.trans (ball_subset_ball (le_max_left _ _))
  obtain ⟨ψ, hψ⟩ := exists_test_window (W := ⟨ball (0 : ℂ) (max L 1), isOpen_ball⟩) φ hsub
  have := TV.integrable_log_test_mul (L := max L 1) (lt_max_of_lt_right one_pos) ψ ψ
  rwa [hψ] at this

theorem integrable_log_norm (h0 : (0 : ℂ) ∉ tsupport (φ : ℂ → ℝ)) :
    Integrable fun z => Real.log ‖z‖ * φ z := by
  have hc : Continuous fun z => Real.log ‖z‖ * φ z := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z = 0
    · have h1 : (fun z => Real.log ‖z‖ * φ z) =ᶠ[𝓝 z] fun _ => 0 := by
        rw [hz]
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h0] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
      exact continuousAt_const.congr h1.symm
    · exact ((continuous_norm.continuousAt).log (norm_ne_zero_iff.2 hz)).mul φ.continuous.continuousAt
  exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

theorem farKer_integral (h0 : (0 : ℂ) ∉ tsupport (φ : ℂ → ℝ)) (s : ℝ) :
    Integrable (fun p : ℂ × ℂ => φ p.1 * φ p.2 * farKer s p.1 p.2)
      ((volume : Measure ℂ).prod volume) ∧
    ∫ p : ℂ × ℂ, φ p.1 * φ p.2 * farKer s p.1 p.2 ∂((volume : Measure ℂ).prod volume) =
      farVar φ s := by
  have hi : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hl := integrable_log_norm φ h0
  have i1 := integrable_logCov φ
  have i2 := hl.mul_prod hi
  have i3 := hi.mul_prod hl
  have i4 := (hi.mul_prod hi).const_mul s
  have e : (fun p : ℂ × ℂ => φ p.1 * φ p.2 * farKer s p.1 p.2) = fun p =>
      φ p.1 * (-Real.log ‖p.1 - p.2‖) * φ p.2 + Real.log ‖p.1‖ * φ p.1 * φ p.2 +
        φ p.1 * (Real.log ‖p.2‖ * φ p.2) - s * (φ p.1 * φ p.2) := by
    funext p; unfold farKer; ring
  rw [e]
  refine ⟨((i1.add i2).add i3).sub i4, ?_⟩
  have s1 := integral_sub ((i1.add i2).add i3) i4
  have s2 := integral_add (i1.add i2) i3
  have s3 := integral_add i1 i2
  simp only [Pi.add_apply] at s1 s2 s3
  rw [s1, s2, s3,
    integral_const_mul, integral_prod_mul (fun z => Real.log ‖z‖ * φ z) (φ : ℂ → ℝ),
    integral_prod_mul (φ : ℂ → ℝ) (fun z => Real.log ‖z‖ * φ z),
    integral_prod_mul (φ : ℂ → ℝ) (φ : ℂ → ℝ), integral_prod _ i1]
  unfold farVar mass LQGMetric.logCov
  ring

variable {e : PlaneRay}

/-- **The variance outside a small hull.** -/
theorem far_green (he : e.generated) {s ρ : ℝ} (hρ : 0 < ρ) (hs : 160 * Real.exp s ≤ ρ)
    (hW : points W ⊆ e.exterior s) (hφ : ∀ z ∈ tsupport (φ : ℂ → ℝ), ρ ≤ ‖z‖) :
    |greenCov (e.outside s) φ φ - farVar φ s| ≤ 130 * Real.exp s / ρ * (∫ z, |φ z|) ^ 2 := by
  obtain ⟨ψ, hψ, -⟩ := exists_push (U := dWin) (jd he hW) (ji he hW) (jm he hW) φ
  have h0 : (0 : ℂ) ∉ tsupport (φ : ℂ → ℝ) := fun h => by
    have := hφ 0 h; rw [norm_zero] at this; linarith
  have h1 := green_step he s 0 hW hψ
  rw [NNReal.coe_zero, add_zero, N21_1Pair.radial_residual_zero ((inward_valid he s).2 0
    (show ((0 : ℝ≥0) : ℝ≥0∞) < ⊤ from ENNReal.coe_lt_top))] at h1
  obtain ⟨ψ₁, hψ₁⟩ := exists_test_window (W := ⟨ball (0 : ℂ) 1, isOpen_ball⟩) ψ (by
    have := ψ.tsupport_subset
    exact this.trans (le_of_eq N21_1Pair.points_diskWin))
  have h2 := TV.zeroGFFTestCov_disk_eq_discG one_pos ψ₁ ψ₁
  have i2 := TV.integrable_discG_test_mul one_pos ψ₁ ψ₁
  rw [hψ₁] at h2 i2
  have h3 : greenCov D ψ ψ = ∫ z, φ z * ∫ z', φ z' * discG 0 1 (e.jCoord s z) (e.jCoord s z') := by
    refine h2.trans ?_
    rw [integral_prod _ i2]
    have a1 : ∀ x, (∫ y, ψ x * ψ y * discG 0 1 x y) =
        (∫ z', φ z' * discG 0 1 x (e.jCoord s z')) * ψ x := fun x => by
      have h := hψ.integral (jd he hW) (ji he hW) (jm he hW) (fun y => discG 0 1 x y)
      have b1 : (∫ z', φ z' * discG 0 1 x (e.jCoord s z')) = ∫ y, discG 0 1 x y * ψ y := by
        rw [h]; exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
      rw [b1, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun y => by
        show ψ x * ψ y * discG 0 1 x y = discG 0 1 x y * ψ y * ψ x; ring)
    rw [integral_congr_ae (Eventually.of_forall a1), hψ.integral (jd he hW) (ji he hW) (jm he hW)
      (fun x => ∫ z', φ z' * discG 0 1 x (e.jCoord s z'))]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  let J : ℂ → ℂ := (points W).piecewise (e.jCoord s) fun _ => 0
  have hJ : Measurable J := (jd he hW).continuousOn.measurable_piecewise continuousOn_const
    W.isOpen.measurableSet
  have hzero : ∀ z ∉ points W, φ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
  have h4 : (∫ z, φ z * ∫ z', φ z' * discG 0 1 (e.jCoord s z) (e.jCoord s z')) =
      ∫ z, φ z * ∫ z', φ z' * discG 0 1 (J z) (J z') := by
    have b : ∀ (g : ℂ → ℝ) z, φ z * g (e.jCoord s z) = φ z * g (J z) := fun g z => by
      by_cases hz : z ∈ points W
      · rw [show J z = e.jCoord s z from piecewise_eq_of_mem _ _ _ hz]
      · rw [hzero z hz, zero_mul, zero_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    refine (b (fun x => ∫ z', φ z' * discG 0 1 x (e.jCoord s z')) z).trans ?_
    show φ z * _ = φ z * _
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun z' => b (fun y => discG 0 1 (J z) y) z')
  obtain ⟨hki, hk⟩ := farKer_integral φ h0 s
  rw [h1, h3, h4, ← hk]
  have hma : Measurable (Function.uncurry fun z z' => discG 0 1 (J z) (J z')) :=
    measurable_discG.comp (f := fun p : ℂ × ℂ => (J p.1, J p.2))
      ((hJ.comp measurable_fst).prodMk (hJ.comp measurable_snd))
  refine kernel_compare φ.continuous φ.hasCompactSupport hma
    (measurable_farKer s) hki fun z z' hz hz' hne => ?_
  have hzt := subset_tsupport _ hz
  have hzt' := subset_tsupport _ hz'
  rw [show J z = e.jCoord s z from piecewise_eq_of_mem _ _ _ (φ.tsupport_subset hzt),
    show J z' = e.jCoord s z' from piecewise_eq_of_mem _ _ _ (φ.tsupport_subset hzt')]
  exact far_kernel he hρ hs (hφ z hzt) (hφ z' hzt') hne

end Test

end IGBlueprint.Lib.N21_3Fin
