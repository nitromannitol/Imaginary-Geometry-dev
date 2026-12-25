import MoT.S03A6AW
import MoT.S03A1BG
import MoT.S03A5D
import MoT.S03A6AA

/-!
# 3.A6a, part B: the box of diameter `O(r)` at height comparable to `r = e^{-ρ}`

`box_field`: the bound `C r^{(2-k/2) q + k q (1-q)}` of the text for the approximants, any mean over scales at most `r`.
`box_lim`: the same for the area, with a measurable majorant (so the measurability of `qArea` is not needed).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A6A

open MoT.S03A5 MoT.S03A1B MoT.S03F1 MoT.S03A1A MoT.S03A2

/-- The ball of radius `r = e^{-ρ}` around `z₀`: the double ball is in `U`, and there the covariance is `-log|z-w| + log(1/r) + O(M)`. -/
structure Box (U : Window) (g : ℂ → ℂ → ℝ) (z₀ : ℂ) (ρ M : ℝ) : Prop where
  sub : Metric.closedBall z₀ (2 * Real.exp (-ρ)) ⊆ points U
  rest : ∀ z ∈ Metric.closedBall z₀ (2 * Real.exp (-ρ)), ∀ w ∈ Metric.closedBall z₀ (2 * Real.exp (-ρ)),
    |-Real.log ‖z - star w‖ + sy U g z w - ρ| ≤ M

/-- The exponent of the text, `(2 - k/2) q + k q (1 - q)`. -/
def fexp (γ q : ℝ) : ℝ := (2 - γ ^ 2 / 2) * q + γ ^ 2 * q * (1 - q)

/-- The averaged mass of the ball. -/
def bmass (γ : ℝ) {U : Window} (κ : Measure ℝ) (z₀ : ℂ) (r : ℝ) (h : Fld U) : ℝ≥0∞ :=
  ∫⁻ i, ENNReal.ofReal (areaDens γ h i.1 i.2) ∂κ.prod (volume.restrict (Metric.ball z₀ r))

theorem meas_dens (γ : ℝ) (U : Window) : Measurable fun p : Fld U × (ℝ × ℂ) => ENNReal.ofReal (areaDens γ p.1 p.2.1 p.2.2) := by
  have h0 : Measurable fun p : (ℝ × ℂ) × Fld U => areaDens γ p.2 p.1.1 p.1.2 := measurable_molDens isMoll_bulkBump γ U
  generalize (areaDens γ : Fld U → ℝ → ℂ → ℝ) = F at h0 ⊢
  exact (h0.comp measurable_swap).ennreal_ofReal

theorem meas_dens1 (γ : ℝ) {U : Window} (h : Fld U) : Measurable fun i : ℝ × ℂ => ENNReal.ofReal (areaDens γ h i.1 i.2) := by
  have h0 : Measurable fun p : (ℝ × ℂ) × Fld U => areaDens γ p.2 p.1.1 p.1.2 := measurable_molDens isMoll_bulkBump γ U
  generalize (areaDens γ : Fld U → ℝ → ℂ → ℝ) = F at h0 ⊢
  exact (h0.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal

theorem meas_bmass (γ : ℝ) {U : Window} (κ : Measure ℝ) [SFinite κ] (z₀ : ℂ) (r : ℝ) : Measurable (bmass (U := U) γ κ z₀ r) :=
  (meas_dens γ U).lintegral_prod_right'

theorem vol_ball (z₀ : ℂ) (ρ : ℝ) : volume (Metric.ball z₀ (Real.exp (-ρ))) = ex (-(2 * ρ) + Real.log π) := by
  rw [Complex.volume_ball, ex, Real.exp_add, Real.exp_log Real.pi_pos, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2
  · congr 1; push_cast; ring_nf
  · exact Real.toNNReal_coe.symm

theorem box_field {γ : ℝ} {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (U : Window) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), Cts U g → IsGauss U (lk 1 g) μ id → ∀ (z₀ : ℂ) (ρ : ℝ), Box U g z₀ ρ M →
      ∀ κ : Measure ℝ, IsProbabilityMeasure κ → (∀ᵐ s ∂κ, ρ ≤ s) →
        ∫⁻ h, bmass γ κ z₀ (Real.exp (-ρ)) h ^ q ∂μ ≤ ENNReal.ofReal (C * Real.exp (-ρ) ^ fexp γ q) := by
  obtain ⟨B, hB, pφ⟩ := dns_bulk.prof
  set k := γ ^ 2 with hk
  have hk0 : 0 ≤ k := sq_nonneg γ
  set E := 2 * B + 80 + M with hE
  set I := logEnergy bulkBump with hI
  refine ⟨Real.exp (q * (k * E / 2 + k / 2 * |I| + Real.log π) + 3 / 2 * |k * E|), (Real.exp_pos _).le, ?_⟩
  intro U g μ hg hμ z₀ ρ hb κ hκ hκs
  have hP := hμ.prob
  have hr := Real.exp_pos (-ρ)
  set r := Real.exp (-ρ) with hrd
  -- the kernel
  set f : ℂ → ℂ → ℝ := fun z w => -Real.log ‖z - star w‖ + sy U g z w with hf
  have ek : lk 1 (sy U g) = lk 0 f := by funext z w; simp only [lk, hf]; ring
  have mf : Measurable fun p : ℂ × ℂ => f p.1 p.2 :=
    (Real.measurable_log.comp (measurable_fst.sub (continuous_star.measurable.comp measurable_snd)).norm).neg.add (measurable_sy hg)
  -- the tests
  have hadm : Adm U (id : ℂ → ℂ) (Metric.closedBall z₀ r) ρ bulkBump := by
    refine ⟨isMoll_bulkBump.smooth, dns_bulk.comp, fun t ht s hs z hz => hb.sub ?_⟩
    have hz1 : ‖z‖ ≤ 1 := by
      have : tsupport bulkBump ⊆ Metric.closedBall 0 1 := closure_minimal (fun w hw => by
        by_contra h
        rw [mem_closedBall_zero_iff, not_le] at h
        exact hw (isMoll_bulkBump.supp w h.le)) Metric.isClosed_closedBall
      simpa using this hz
    have h2 : Real.exp (-s) ≤ r := Real.exp_le_exp.2 (by linarith)
    rw [Metric.mem_closedBall, dist_eq_norm] at ht ⊢
    calc ‖id t + Real.exp (-s) • z - z₀‖ = ‖(t - z₀) + Real.exp (-s) • z‖ := by congr 1; simp only [id]; ring
      _ ≤ ‖t - z₀‖ + ‖Real.exp (-s) • z‖ := norm_add_le _ _
      _ ≤ r + r * 1 := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact add_le_add ht (mul_le_mul h2 hz1 (norm_nonneg _) hr.le)
      _ = 2 * r := by ring
  set T : ℝ → ℂ → Test U := fun s t => asTest U (atScale bulkBump t s) with hT
  have eT : ∀ s, ρ ≤ s → ∀ t ∈ Metric.closedBall z₀ r, (T s t : ℂ → ℝ) = atScale bulkBump t s := fun s hs t ht => by
    obtain ⟨a1, a2, a3⟩ := hadm.good ht hs
    exact asTest_co a1 a2 a3
  have hz0 : z₀ ∈ Metric.closedBall z₀ r := Metric.mem_closedBall_self hr.le
  have near : ∀ s, ρ ≤ s → ∀ t ∈ Metric.closedBall z₀ r, ∀ z, bulkBump (Real.exp s • (z - t)) ≠ 0 → z ∈ Metric.closedBall z₀ (2 * r) :=
    fun s hs t ht z hz => by
      have a1 := bulk_near hz
      have a2 : Real.exp (-s) ≤ r := Real.exp_le_exp.2 (by linarith)
      rw [Metric.mem_closedBall] at ht ⊢
      have := dist_triangle z t z₀
      rw [dist_eq_norm z t] at this; linarith
  -- the covariances
  have cv : ∀ s, ρ ≤ s → ∀ t ∈ Metric.closedBall z₀ r, ∀ s', s ≤ s' → ∀ u ∈ Metric.closedBall z₀ r, ‖u - t‖ ≤ Real.exp (-s) →
      |covK (Yp γ (id : Fld U → Fld U)) μ (T s' u) (T s t) - k * (s + ρ)| ≤ k * E := fun s hs t ht s' hs' u hu hut => by
    rw [covK_Yp hg hμ, eT s hs t ht, eT s' (hs.trans hs') u hu, ek, ← mul_sub, abs_mul, abs_of_nonneg hk0]
    refine mul_le_mul_of_nonneg_left (pair_box pφ mf hs' hut fun z w hz hw => ?_) hk0
    exact hb.rest z (near s' (hs.trans hs') u hu z hz) w (near s hs t ht w hw)
  -- the density
  set W : ℝ≥0∞ := ex (k / 2 * ρ + k * E / 2 + k / 2 * |I|) with hW
  have dW : ∀ s, ρ ≤ s → ∀ t ∈ Metric.closedBall z₀ r, ∀ h : Fld U, ENNReal.ofReal (areaDens γ h s t) ≤
      W * wk (Yp γ (id : Fld U → Fld U)) μ (T s t) h := fun s hs t ht h => by
    have h5 := abs_le.1 (cv s hs t ht s le_rfl t ht (by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le))
    set V := covK (Yp γ (id : Fld U → Fld U)) μ (T s t) (T s t)
    have h6 : areaDens γ h s t ≤ Real.exp (-(k / 2) * (s + I)) * Real.exp (γ * h (T s t)) := by
      unfold areaDens
      split_ifs
      · exact le_rfl
      · positivity
    refine (ENNReal.ofReal_le_ofReal h6).trans ?_
    rw [← Real.exp_add]
    unfold wk
    rw [hW, ← ex_add]
    refine ex_mono ?_
    show _ ≤ _ + (γ * h (T s t) - V / 2)
    have h7 : -(k / 2 * I) ≤ k / 2 * |I| := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le I) (by positivity : 0 ≤ k / 2)
      linarith
    linarith [h5.2]
  have hBK : Metric.ball z₀ r ⊆ Metric.closedBall z₀ r := Metric.ball_subset_closedBall
  have hae : ∀ᵐ i ∂κ.prod (volume.restrict (Metric.ball z₀ r)), ρ ≤ i.1 ∧ i.2 ∈ Metric.closedBall z₀ r := by
    have a1 : ∀ᵐ i ∂κ.prod (volume.restrict (Metric.ball z₀ r)), ρ ≤ i.1 := Measure.quasiMeasurePreserving_fst.ae hκs
    have a2 : ∀ᵐ i ∂κ.prod (volume.restrict (Metric.ball z₀ r)), i.2 ∈ Metric.ball z₀ r :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Metric.isOpen_ball.measurableSet)
    filter_upwards [a1, a2] with i h1 h2 using ⟨h1, hBK h2⟩
  have key := box_small (P := μ) (gauss_Yp (lam := γ) hg hμ) (cent_Yp hg hμ) (m := κ.prod (volume.restrict (Metric.ball z₀ r)))
    (e := fun i => T i.1 i.2) (meas_dens γ U) (W := W) (ex_ne_top _) (hae.mono fun i hi h => dW i.1 hi.1 i.2 hi.2 h) (k := T ρ z₀)
    (meas_Yp measurable_id _) h0 h1 (v := k * (ρ + ρ)) (C := k * E)
    (by linarith [(abs_le.1 (cv ρ le_rfl z₀ hz0 ρ le_rfl z₀ hz0 (by rw [sub_self, norm_zero]; exact hr.le))).2])
    (hae.mono fun i hi => by
      have hi2 := hi.2
      rw [Metric.mem_closedBall, dist_eq_norm] at hi2
      linarith [(abs_le.1 (cv ρ le_rfl z₀ hz0 i.1 hi.1 i.2 hi.2 hi2)).1])
  refine key.trans (le_of_eq ?_)
  have hu : (κ.prod (volume.restrict (Metric.ball z₀ r))) univ = ex (-(2 * ρ) + Real.log π) := by
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, Measure.restrict_apply_univ, vol_ball]
  rw [hu, hW, ← ex_add, ex_rpow, ← ex_add, hrd, ← Real.exp_mul, ← Real.exp_add]
  unfold ex fexp
  congr 2
  rw [← hk]; ring

/-- **The moment of the area of one box**, with a measurable majorant. -/
theorem box_lim {γ : ℝ} {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (U : Window) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), Cts U g → IsGauss U (lk 1 g) μ id →
      (∀ᵐ h ∂μ, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)) → ∀ (z₀ : ℂ) (ρ : ℝ), Box U g z₀ ρ M →
        ∃ F : Fld U → ℝ≥0∞, Measurable F ∧ ∫⁻ h, F h ∂μ ≤ ENNReal.ofReal (C * Real.exp (-ρ) ^ fexp γ q) ∧
          ∀ᵐ h ∂μ, qArea γ h (Metric.ball z₀ (Real.exp (-ρ))) ^ q ≤ F h := by
  obtain ⟨C, hC, H⟩ := box_field (γ := γ) h0 h1 M
  refine ⟨C, hC, fun U g μ hg hμ hl z₀ ρ hb => ?_⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, ∀ j ≥ j₀, ρ ≤ 2 ^ j := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ρ (one_lt_two : (1 : ℝ) < 2)
    exact ⟨n, fun j hj => hn.le.trans (pow_le_pow_right₀ one_le_two hj)⟩
  set r := Real.exp (-ρ) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hsub : Metric.closedBall z₀ r ⊆ points U := (Metric.closedBall_subset_closedBall (by linarith)).trans hb.sub
  have hBm : MeasurableSet (Metric.ball z₀ r) := Metric.isOpen_ball.measurableSet
  have mF : ∀ j, Measurable fun h : Fld U => bmass γ (kap (j + j₀)) z₀ r h ^ q := fun j => (meas_bmass γ _ z₀ r).pow_const q
  refine ⟨fun h => liminf (fun j => bmass γ (kap (j + j₀)) z₀ r h ^ q) atTop, Measurable.liminf mF, ?_, ?_⟩
  · refine (lintegral_liminf_le mF).trans (liminf_le_of_le (by isBoundedDefault) fun x hx => ?_)
    obtain ⟨j, hj⟩ := hx.exists
    exact hj.trans (H U g μ hg hμ z₀ ρ hb (kap (j + j₀)) inferInstance ((kap_ae _).mono fun s hs => (hj₀ _ (by omega)).trans hs))
  · filter_upwards [hl] with h hh
    have h3 := vg_open (U := points U) (m := areaSeq γ h) (μ := qArea γ h) hh (G := Metric.ball z₀ r) Metric.isOpen_ball
      ((isCompact_closedBall z₀ r).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall)
      (Metric.closure_ball_subset_closedBall.trans hsub)
    rw [← liminf_nat_add _ j₀] at h3
    have h5 : liminf (fun j => bmass γ (kap (j + j₀)) z₀ r h ^ q) atTop = liminf (fun j => bmass γ (kap (j + j₀)) z₀ r h) atTop ^ q := by
      have := (ENNReal.orderIsoRpow q h0).liminf_apply (f := atTop) (u := fun j => bmass γ (kap (j + j₀)) z₀ r h)
      simpa using this.symm
    rw [h5]
    refine ENNReal.rpow_le_rpow (h3.trans (liminf_le_liminf (Eventually.of_forall fun j => ?_))) h0.le
    show areaApp γ h (2 ^ (j + j₀)) (Metric.ball z₀ r) ≤ _
    have m1 : Measurable fun i : ℝ × ℂ => ENNReal.ofReal (areaDens γ h i.1 i.2) := meas_dens1 γ h
    unfold areaApp bmass
    rw [withDensity_apply _ hBm, Measure.restrict_restrict hBm, inter_eq_left.2 (Metric.ball_subset_closedBall.trans hsub),
      lintegral_prod_symm _ m1.aemeasurable]
    refine lintegral_mono fun t => ?_
    have h2 : (0 : ℝ) < 2 ^ (j + j₀) := by positivity
    unfold kap
    rw [lintegral_smul_measure, smul_eq_mul]
    push_cast
    rw [intervalIntegral.integral_of_le (by linarith), ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl (ofReal_integral_le _)

end MoT.S03A6A
