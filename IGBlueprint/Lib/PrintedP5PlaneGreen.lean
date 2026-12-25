import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N25_2Dual

/-!
# The boundary values off a trace, in the whole plane
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib.N26_1Fin

/-! ## Functions of finite energy are reproduced by the Green form -/

/-- the radial plateau, one on the unit disc and zero outside the disc of radius two -/
def bumpOne : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- the plateau at scale `R` -/
def scaled (R : ℝ) (z : ℂ) : ℝ := bumpOne (R⁻¹ • z)

/-- the average of `n` plateaux at separated scales -/
def cutoff (n : ℕ) (z : ℂ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, scaled ((n : ℝ) * 4 ^ k) z

lemma smooth_scaled (R : ℝ) : smooth (scaled R) :=
  bumpOne.contDiff.comp (contDiff_const_smul R⁻¹)

lemma smooth_cutoff (n : ℕ) : smooth (cutoff n) :=
  contDiff_const.mul (ContDiff.sum fun _ _ => smooth_scaled _)

lemma scaled_one {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) : scaled R z = 1 := by
  refine bumpOne.one_of_mem_closedBall ?_
  show R⁻¹ • z ∈ Metric.closedBall (0 : ℂ) 1
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
    inv_mul_le_iff₀ hR, mul_one]
  exact hz

lemma scaled_zero {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : 2 * R ≤ ‖z‖) : scaled R z = 0 := by
  refine bumpOne.zero_of_le_dist ?_
  show (2 : ℝ) ≤ dist (R⁻¹ • z) 0
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
    le_inv_mul_iff₀ hR, mul_comm]
  exact hz

lemma cutoff_one {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ ≤ n) : cutoff n z = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∀ k ∈ Finset.range n, scaled ((n : ℝ) * 4 ^ k) z = 1 := by
    intro k _
    refine scaled_one (by positivity) (hz.trans ?_)
    exact le_mul_of_one_le_right hn'.le (one_le_pow₀ (by norm_num))
  rw [cutoff, Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ hn'.ne']

lemma cutoff_mem (n : ℕ) (z : ℂ) : cutoff n z ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ ∑ k ∈ Finset.range n, scaled ((n : ℝ) * 4 ^ k) z :=
    Finset.sum_nonneg fun _ _ => bumpOne.nonneg
  have h1 : ∑ k ∈ Finset.range n, scaled ((n : ℝ) * 4 ^ k) z ≤ n := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => bumpOne.le_one).trans ?_
    simp
  refine ⟨mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) h0, ?_⟩
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Nat.cast_nonneg _))).trans
    (inv_mul_le_one_of_le₀ le_rfl (Nat.cast_nonneg _))

lemma compact_cutoff {n : ℕ} (hn : 0 < n) : HasCompactSupport (cutoff n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) (2 * ((n : ℝ) * 4 ^ n))) fun z hz => ?_
  by_contra h
  rw [mem_closedBall_zero_iff, not_le] at h
  refine hz ?_
  have h' : ∀ k ∈ Finset.range n, scaled ((n : ℝ) * 4 ^ k) z = 0 := by
    intro k hk
    refine scaled_zero (by positivity) (le_trans ?_ h.le)
    have : (4 : ℝ) ^ k ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hk).le
    gcongr
  rw [cutoff, Finset.sum_eq_zero h', mul_zero]

lemma fderiv_scaled (R : ℝ) (z : ℂ) :
    fderiv ℝ (scaled R) z = R⁻¹ • fderiv ℝ bumpOne (R⁻¹ • z) := by
  have h : HasFDerivAt bumpOne (fderiv ℝ bumpOne (R⁻¹ • z)) (R⁻¹ • z) :=
    ((bumpOne.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => R⁻¹ • w) (R⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_smul R⁻¹
  have h3 : HasFDerivAt (scaled R)
      ((fderiv ℝ bumpOne (R⁻¹ • z)).comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z := h.comp z h2
  rw [h3.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]

/-- the gradient of the plateau at scale `R` lives on the annulus between `R` and `2R` -/
lemma annulus_of_ne {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : fderiv ℝ (scaled R) z ≠ 0) :
    R ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * R := by
  constructor
  · by_contra h
    rw [not_le] at h
    refine hz ?_
    have he : scaled R =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
      exact scaled_one hR (le_of_lt hw)
    rw [he.fderiv_eq, fderiv_fun_const]
    rfl
  · by_contra h
    rw [not_le] at h
    refine hz ?_
    have he : scaled R =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with w hw
      exact scaled_zero hR (le_of_lt hw)
    rw [he.fderiv_eq, fderiv_fun_const]
    rfl

lemma fderiv_cutoff (n : ℕ) (z : ℂ) : fderiv ℝ (cutoff n) z =
    (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, fderiv ℝ (scaled ((n : ℝ) * 4 ^ k)) z := by
  have hd : ∀ k ∈ Finset.range n, DifferentiableAt ℝ (scaled ((n : ℝ) * 4 ^ k)) z :=
    fun _ _ => (smooth_scaled _).differentiable (by simp) z
  have h : cutoff n = fun w => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, scaled ((n : ℝ) * 4 ^ k) w := rfl
  rw [h, fderiv_fun_const_smul (DifferentiableAt.fun_sum hd), fderiv_fun_sum hd]

lemma norm_sq_sum_single {E : Type*} [SeminormedAddCommGroup E] (s : Finset ℕ) (v : ℕ → E)
    (h : ∀ i ∈ s, ∀ j ∈ s, v i ≠ 0 → v j ≠ 0 → i = j) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  by_cases h0 : ∀ i ∈ s, v i = 0
  · rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero fun i hi => by rw [h0 i hi]; simp]
    simp
  push Not at h0
  obtain ⟨i, hi, hvi⟩ := h0
  have h1 : ∀ j ∈ s, j ≠ i → v j = 0 := fun j hj hne => by
    by_contra hvj
    exact hne (h j hj i hi hvj hvi)
  rw [Finset.sum_eq_single_of_mem i hi h1,
    Finset.sum_eq_single_of_mem i hi fun j hj hne => by rw [h1 j hj hne]; simp]

/-- the Dirichlet integral of one plateau, at every scale -/
def bumpEnergy : ℝ := ∫ z, ‖fderiv ℝ bumpOne z‖ ^ 2

lemma integral_scaled {R : ℝ} (hR : 0 < R) :
    ∫ z, ‖fderiv ℝ (scaled R) z‖ ^ 2 = bumpEnergy := by
  have h : (fun z => ‖fderiv ℝ (scaled R) z‖ ^ 2) =
      fun z => (R ^ 2)⁻¹ * ‖fderiv ℝ bumpOne (R⁻¹ • z)‖ ^ 2 := by
    funext z
    rw [fderiv_scaled, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, mul_pow, inv_pow]
  rw [h, integral_const_mul,
    Measure.integral_comp_inv_smul volume (fun z : ℂ => ‖fderiv ℝ bumpOne z‖ ^ 2) R,
    Complex.finrank_real_complex, abs_of_nonneg (sq_nonneg R), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 hR.ne'), one_mul]
  rfl

lemma continuous_gradSq {u : ℂ → ℝ} (hu : smooth u) :
    Continuous fun z => ‖fderiv ℝ u z‖ ^ 2 :=
  (hu.continuous_fderiv (by simp)).norm.pow 2

lemma integrable_gradSq {u : ℂ → ℝ} (hu : smooth u) (hc : HasCompactSupport u) :
    Integrable fun z => ‖fderiv ℝ u z‖ ^ 2 :=
  (continuous_gradSq hu).integrable_of_hasCompactSupport
    ((hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp))

lemma integral_cutoff {n : ℕ} (hn : 0 < n) :
    ∫ z, ‖fderiv ℝ (cutoff n) z‖ ^ 2 = bumpEnergy / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : ∀ k : ℕ, (0 : ℝ) < n * 4 ^ k := fun k => by positivity
  have hdis : ∀ z : ℂ, ∀ i j : ℕ, fderiv ℝ (scaled ((n : ℝ) * 4 ^ i)) z ≠ 0 →
      fderiv ℝ (scaled ((n : ℝ) * 4 ^ j)) z ≠ 0 → ¬ i < j := by
    intro z i j hi hj hij
    have h1 := (annulus_of_ne (hR i) hi).2
    have h2 := (annulus_of_ne (hR j) hj).1
    have h3 : (4 : ℝ) ^ (i + 1) ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) hij
    have h4 : (n : ℝ) * (4 ^ i * 4) ≤ n * 4 ^ j :=
      mul_le_mul_of_nonneg_left (by rwa [pow_succ] at h3) hn'.le
    nlinarith [hR i]
  have h : (fun z => ‖fderiv ℝ (cutoff n) z‖ ^ 2) = fun z => ((n : ℝ) ^ 2)⁻¹ *
      ∑ k ∈ Finset.range n, ‖fderiv ℝ (scaled ((n : ℝ) * 4 ^ k)) z‖ ^ 2 := by
    funext z
    rw [fderiv_cutoff, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hn'.le, inv_pow,
      norm_sq_sum_single]
    intro i _ j _ hi hj
    exact le_antisymm (not_lt.1 (hdis z j i hj hi)) (not_lt.1 (hdis z i j hi hj))
  have hint : ∀ k ∈ Finset.range n,
      Integrable fun z => ‖fderiv ℝ (scaled ((n : ℝ) * 4 ^ k)) z‖ ^ 2 := by
    intro k _
    refine integrable_gradSq (smooth_scaled _) (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℂ) (2 * ((n : ℝ) * 4 ^ k))) fun z hz => ?_)
    by_contra h'
    rw [mem_closedBall_zero_iff, not_le] at h'
    exact hz (scaled_zero (hR k) h'.le)
  rw [h, integral_const_mul, integral_finsetSum _ hint,
    Finset.sum_congr rfl fun k _ => integral_scaled (hR k), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sq, mul_inv, mul_assoc, ← mul_assoc (n : ℝ)⁻¹ (n : ℝ),
    inv_mul_cancel₀ hn'.ne', one_mul, inv_mul_eq_div]

/-- the energies of `(cutoff n - 1) f` go to zero -/
lemma tendsto_cutoff_energy {f : ℂ → ℝ} (hf : smooth f) {B : ℝ} (hB : ∀ z, |f z| ≤ B)
    (hE : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2) :
    (∀ n : ℕ, 0 < n → Integrable fun z => ‖fderiv ℝ (fun w => cutoff n w * f w - f w) z‖ ^ 2) ∧
    Tendsto (fun n : ℕ => ∫ z, ‖fderiv ℝ (fun w => cutoff n w * f w - f w) z‖ ^ 2)
      atTop (𝓝 0) := by
  set F : ℕ → ℂ → ℝ := fun n z => (1 - cutoff n z) ^ 2 * ‖fderiv ℝ f z‖ ^ 2 with hF
  have hFle : ∀ n z, F n z ≤ ‖fderiv ℝ f z‖ ^ 2 := by
    intro n z
    have h := cutoff_mem n z
    refine mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ?_ ?_)
    · linarith [h.2]
    · linarith [h.1]
  have hF0 : ∀ n z, 0 ≤ F n z := fun n z => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hFm : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
    (((continuous_const.sub (smooth_cutoff n).continuous).pow 2).mul
      (continuous_gradSq hf)).aestronglyMeasurable
  have hFi : ∀ n, Integrable (F n) := fun n => hE.mono' (hFm n) (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (hF0 n z)]; exact hFle n z)
  have hbound : ∀ n z, ‖fderiv ℝ (fun w => cutoff n w * f w - f w) z‖ ^ 2 ≤
      2 * F n z + 2 * B ^ 2 * ‖fderiv ℝ (cutoff n) z‖ ^ 2 := by
    intro n z
    have h1 : HasFDerivAt (cutoff n) (fderiv ℝ (cutoff n) z) z :=
      ((smooth_cutoff n).differentiable (by simp) z).hasFDerivAt
    have h2 : HasFDerivAt f (fderiv ℝ f z) z := (hf.differentiable (by simp) z).hasFDerivAt
    have h3 := (h1.fun_mul h2).fun_sub h2
    have h4 : fderiv ℝ (fun w => cutoff n w * f w - f w) z =
        (cutoff n z - 1) • fderiv ℝ f z + f z • fderiv ℝ (cutoff n) z := by
      rw [h3.fderiv, sub_smul, one_smul]; abel
    have h5 : ‖fderiv ℝ (fun w => cutoff n w * f w - f w) z‖ ≤
        (1 - cutoff n z) * ‖fderiv ℝ f z‖ + B * ‖fderiv ℝ (cutoff n) z‖ := by
      rw [h4]
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 (cutoff_mem n z).2)]
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans ?_
    have h6 : F n z = ((1 - cutoff n z) * ‖fderiv ℝ f z‖) ^ 2 := (mul_pow _ _ 2).symm
    rw [h6]
    nlinarith [sq_nonneg ((1 - cutoff n z) * ‖fderiv ℝ f z‖ - B * ‖fderiv ℝ (cutoff n) z‖)]
  have hsm : ∀ n, smooth fun w => cutoff n w * f w - f w :=
    fun n => ((smooth_cutoff n).mul hf).sub hf
  have hmaj : ∀ n : ℕ, 0 < n → Integrable fun z =>
      2 * F n z + 2 * B ^ 2 * ‖fderiv ℝ (cutoff n) z‖ ^ 2 := fun n hn =>
    ((hFi n).const_mul 2).add
      ((integrable_gradSq (smooth_cutoff n) (compact_cutoff hn)).const_mul _)
  have hint : ∀ n : ℕ, 0 < n →
      Integrable fun z => ‖fderiv ℝ (fun w => cutoff n w * f w - f w) z‖ ^ 2 := fun n hn =>
    (hmaj n hn).mono' (continuous_gradSq (hsm n)).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbound n z)
  refine ⟨hint, ?_⟩
  have hFt : Tendsto (fun n => ∫ z, F n z) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun z => ‖fderiv ℝ f z‖ ^ 2)
      (F := F) (f := fun _ => (0 : ℝ)) (μ := volume) hFm hE
      (fun n => ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hF0 n z)]; exact hFle n z)
      (ae_of_all _ fun z => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (⌈‖z‖⌉₊ + 1)] with n hn
        have h1 : ‖z‖ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
        show 0 = F n z
        rw [hF]
        simp only [cutoff_one (show 0 < n by omega) h1, sub_self]
        ring)
    simpa using h
  have hup : Tendsto (fun n : ℕ => 2 * (∫ z, F n z) + 2 * B ^ 2 * (bumpEnergy / n)) atTop (𝓝 0) := by
    have h := (hFt.const_mul 2).add
      ((tendsto_const_div_atTop_nhds_zero_nat bumpEnergy).const_mul (2 * B ^ 2))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n => integral_nonneg fun z => sq_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine (integral_mono (hint n hn) (hmaj n hn) (hbound n)).trans (le_of_eq ?_)
  rw [integral_add ((hFi n).const_mul 2)
    ((integrable_gradSq (smooth_cutoff n) (compact_cutoff hn)).const_mul _), integral_const_mul,
    integral_const_mul, integral_cutoff hn]

lemma sq_apply_le (L : ℂ →L[ℝ] ℝ) : L 1 ^ 2 + L Complex.I ^ 2 ≤ ‖L‖ ^ 2 := by
  set a := L 1 with ha
  set b := L Complex.I with hb
  set z : ℂ := a • (1 : ℂ) + b • Complex.I with hz
  have h1 : L z = a ^ 2 + b ^ 2 := by
    rw [hz, map_add, map_smul, map_smul, ← ha, ← hb, smul_eq_mul, smul_eq_mul, sq, sq]
  have h2 : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz]
    simp [sq]
  have h3 : a ^ 2 + b ^ 2 ≤ ‖L‖ * ‖z‖ := by
    rw [← h1]; exact (le_abs_self _).trans (L.le_opNorm z)
  have h4 : (a ^ 2 + b ^ 2) ^ 2 ≤ ‖L‖ ^ 2 * (a ^ 2 + b ^ 2) := by
    rw [← h2]
    have h5 := pow_le_pow_left₀ (by positivity) h3 2
    rwa [mul_pow, ← h2] at h5
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg a) (sq_nonneg b)) with h | h
  · rw [← h]; positivity
  · rw [sq (a ^ 2 + b ^ 2)] at h4
    exact le_of_mul_le_mul_right h4 h

lemma contDiff_dir {u : ℂ → ℝ} (hu : smooth u) (v : ℂ) : smooth fun w => fderiv ℝ u w v :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

lemma parts {a u : ℂ → ℝ} (ha : smooth a) (hc : HasCompactSupport a) (hu : smooth u) (v : ℂ) :
    ∫ z, a z * d2 u v z = -∫ z, fderiv ℝ a z v * fderiv ℝ u z v := by
  have hg := contDiff_dir hu v
  have hg2 := contDiff_dir hg v
  have ha' := contDiff_dir ha v
  have hc' : HasCompactSupport fun z => fderiv ℝ a z v := hc.fderiv_apply ℝ v
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((ha'.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc'.mul_right)
    ((ha.continuous.mul hg2.continuous).integrable_of_hasCompactSupport hc.mul_right)
    ((ha.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => ha.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

/-- integration by parts against a compactly supported function, in Dirichlet form -/
lemma abs_integral_negLap {a u : ℂ → ℝ} (ha : smooth a) (hc : HasCompactSupport a) (hu : smooth u)
    (hE : Integrable fun z => ‖fderiv ℝ u z‖ ^ 2) :
    |∫ z, a z * negLap u z| ≤
      (2 * π)⁻¹ * ((∫ z, ‖fderiv ℝ a z‖ ^ 2) / 2 + (∫ z, ‖fderiv ℝ u z‖ ^ 2) / 2) := by
  have hi : ∀ v : ℂ, Integrable fun z => a z * d2 u v z := fun v =>
    (ha.continuous.mul (contDiff_dir (contDiff_dir hu v) v).continuous).integrable_of_hasCompactSupport
      hc.mul_right
  have hj : ∀ v : ℂ, Integrable fun z => fderiv ℝ a z v * fderiv ℝ u z v := fun v =>
    ((contDiff_dir ha v).continuous.mul
      (contDiff_dir hu v).continuous).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_right
  have h1 : ∫ z, a z * negLap u z = (2 * π)⁻¹ * ∫ z, (fderiv ℝ a z 1 * fderiv ℝ u z 1 +
      fderiv ℝ a z Complex.I * fderiv ℝ u z Complex.I) := by
    have h2 : (fun z => a z * negLap u z) =
        fun z => (-(2 * π)⁻¹) * (a z * d2 u 1 z + a z * d2 u Complex.I z) := by
      funext z; unfold negLap; ring
    rw [h2, integral_const_mul, integral_add (hi 1) (hi _), parts ha hc hu, parts ha hc hu,
      integral_add (hj 1) (hj _)]
    ring
  have hA := integrable_gradSq ha hc
  have h3 : |∫ z, (fderiv ℝ a z 1 * fderiv ℝ u z 1 +
        fderiv ℝ a z Complex.I * fderiv ℝ u z Complex.I)| ≤
      ∫ z, (‖fderiv ℝ a z‖ ^ 2 / 2 + ‖fderiv ℝ u z‖ ^ 2 / 2) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hA.div_const 2).add (hE.div_const 2))
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h4 := sq_apply_le (fderiv ℝ a z)
    have h5 := sq_apply_le (fderiv ℝ u z)
    constructor
    · nlinarith [sq_nonneg (fderiv ℝ a z 1 + fderiv ℝ u z 1),
        sq_nonneg (fderiv ℝ a z Complex.I + fderiv ℝ u z Complex.I)]
    · nlinarith [sq_nonneg (fderiv ℝ a z 1 - fderiv ℝ u z 1),
        sq_nonneg (fderiv ℝ a z Complex.I - fderiv ℝ u z Complex.I)]
  rw [integral_add (hA.div_const 2) (hE.div_const 2), integral_div, integral_div] at h3
  rw [h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

lemma negLap_sub {a u : ℂ → ℝ} (ha : smooth a) (hu : smooth u) (z : ℂ) :
    negLap (fun w => a w - u w) z = negLap a z - negLap u z := by
  have h : ∀ v : ℂ, d2 (fun w => a w - u w) v z = d2 a v z - d2 u v z := by
    intro v
    have h1 : (fun w => fderiv ℝ (fun w => a w - u w) w v) =
        fun w => fderiv ℝ a w v - fderiv ℝ u w v := by
      funext w
      rw [fderiv_fun_sub (ha.differentiable (by simp) w) (hu.differentiable (by simp) w)]
      rfl
    unfold d2
    rw [h1, fderiv_fun_sub ((contDiff_dir ha v).differentiable (by simp) z)
      ((contDiff_dir hu v).differentiable (by simp) z)]
    rfl
  unfold negLap
  rw [h, h]
  ring

/-- **A bounded function of finite energy that vanishes off `A` is the Green potential of its
Laplacian**, with no decay at infinity. -/
theorem greenCov_lap_energy {A : Window} (hA : ZBAdmissible A) {f : ℂ → ℝ} (hf : smooth f)
    (hfA : tsupport f ⊆ (A : Set ℂ)) {B : ℝ} (hB : ∀ z, |f z| ≤ B)
    (hE : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2) (Φ : Test A) (hΦ : ∀ z, Φ z = negLap f z)
    (φ : Test A) : greenCov (points A) Φ φ = ∫ z, f z * φ z := by
  obtain ⟨hint, htend⟩ := tendsto_cutoff_energy hf hB hE
  have hmem : ∀ n : ℕ, 0 < n → (fun w => cutoff n w * f w) ∈ zeroSpace (A : Set ℂ) := by
    intro n hn
    exact ⟨(smooth_cutoff n).mul hf, (compact_cutoff hn).mul_right,
      (tsupport_mul_subset_right.trans hfA)⟩
  set D : ℕ → ℝ := fun n =>
    (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ (fun w => cutoff n w * f w - f w) z‖ ^ 2 with hD
  have hD0 : Tendsto D atTop (𝓝 0) := by
    have h := htend.const_mul (2 * π)⁻¹
    rw [mul_zero] at h
    exact h
  set c := greenCov (points A) φ φ with hc
  have hc0 : 0 ≤ c := greenCov_nonneg hA le_rfl φ
  have hkey : ∀ᶠ n : ℕ in atTop, (greenCov (points A) Φ φ - ∫ z, f z * φ z) ^ 2 ≤ D n * c := by
    obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℂ)
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ⌈R⌉₊] with n hn hnR
    set θ : zsSub (A : Set ℂ) := ⟨fun w => cutoff n w * f w, hmem n hn⟩ with hθ
    set e : Test A := cmTestOn θ - Φ with he
    have heq : ∀ z, e z = negLap (fun w => cutoff n w * f w - f w) z := by
      intro z
      have h1 : e z = cmTestOn θ z - Φ z := rfl
      rw [h1, coe_cmTestOn, hΦ, negLap_sub ((smooth_cutoff n).mul hf) hf]
    have hsum : e + Φ = cmTestOn θ := sub_add_cancel _ _
    have hlin : greenCov (points A) e φ + greenCov (points A) Φ φ = ∫ z, f z * φ z := by
      rw [← greenCov_add_left hA le_rfl, hsum, coe_cmTestOn, greenCov_lap hA le_rfl (hmem n hn)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : φ z = 0
      · simp [hz]
      have h1 : ‖z‖ ≤ n := by
        have h2 := hR (subset_tsupport _ hz)
        rw [mem_closedBall_zero_iff] at h2
        exact h2.trans ((Nat.le_ceil _).trans (by exact_mod_cast hnR))
      simp [cutoff_one hn h1]
    have hee : greenCov (points A) e e ≤ D n := by
      refine IGBlueprint.Lib.N25_2.zeroGFFTestCov_le_of_dual hA e fun a ha => ?_
      have h1 := abs_integral_negLap (a := a) (u := fun w => cutoff n w * f w - f w) ha.1 ha.2.1
        (((smooth_cutoff n).mul hf).sub hf) (hint n hn)
      have h2 : ∫ x, a x * e x = ∫ z, a z * negLap (fun w => cutoff n w * f w - f w) z := by
        simp only [heq]
      have h3 : dirichletEnergyOn (A : Set ℂ) a = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ a z‖ ^ 2 := by
        unfold dirichletEnergyOn
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro z hz
        rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (ha.2.2 h))]
        simp
      rw [h2, h3]
      refine h1.trans (le_of_eq ?_)
      simp only [hD]
      ring
    have hcs : greenCov (points A) e φ ^ 2 ≤ greenCov (points A) e e * c := by
      have h1 : ∀ t : ℝ, 0 ≤ greenCov (points A) e e * (t * t) +
          (2 * greenCov (points A) e φ) * t + c := by
        intro t
        have h2 := greenCov_nonneg hA le_rfl (t • e + φ)
        rw [greenCov_quad hA le_rfl] at h2
        rw [hc]
        linarith
      have h3 := discrim_le_zero h1
      unfold discrim at h3
      nlinarith
    have h4 : greenCov (points A) Φ φ - ∫ z, f z * φ z = -greenCov (points A) e φ := by
      linarith
    rw [h4, neg_sq]
    exact hcs.trans (mul_le_mul_of_nonneg_right hee hc0)
  have h0 : (greenCov (points A) Φ φ - ∫ z, f z * φ z) ^ 2 ≤ 0 := by
    have h1 : Tendsto (fun n => D n * c) atTop (𝓝 0) := by simpa using hD0.mul_const c
    exact ge_of_tendsto h1 hkey
  have h2 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h0 (sq_nonneg _))
  linarith

end IGBlueprint.PrintedP5
