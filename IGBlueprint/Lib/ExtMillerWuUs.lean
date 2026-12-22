import IGBlueprint.Lib.ExtMillerWuWinD
import InteractingSLE.Foundations.SLE.SpaceFilling.AreaMoment

/-!
# Miller–Wu, intersection dimension: the one-point sum for the upper bound
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open QuantumZipper QuantumZipper.RS InteractingSLE QuantumZipper.UnzipInvariance
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {κ r : ℝ}

theorem rsZeta_eq (κ r : ℝ) : rsZeta κ r = 2 * r - gg κ r := rfl

/-- The derivative of the inverse map at a point where the image is not low. -/
def dV (T M : ℝ) (W : ℝ → ℝ) (z : ℂ) : ℝ :=
  if 1 / M ≤ (fwdMapInv W T z).im then ‖deriv (fwdMapInv W T) z‖ else 0

/-- **The one-point moment.** -/
theorem Gb.upper_moment (h : Gb P B) (hκ : 0 < κ) (hr : 0 ≤ r) (hζ : 0 ≤ rsZeta κ r) (hlam : 0 < rsLam κ r) (T : ℝ≥0)
    {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    ∫⁻ ω, ENNReal.ofReal (dV T M (drive κ B ω) z ^ rsLam κ r) ∂P ≤
      ENNReal.ofReal (M ^ rsZeta κ r * (z.im ^ (-gg κ r) * ‖z‖ ^ (2 * r))) := by
  have hy : 0 < z.im := hz
  have hn : 0 < ‖z‖ := hy.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm z))
  have h1 := rs_martingale_bound (isBrownianReal_revBM h.bm h.c T) hκ hr T.coe_nonneg hz
  have e1 : z.im ^ rsZeta κ r * (z.im / ‖z‖) ^ (-2 * r) = z.im ^ (-gg κ r) * ‖z‖ ^ (2 * r) := by
    rw [Real.div_rpow hy.le hn.le, show (-2 * r) = -(2 * r) by ring, Real.rpow_neg hn.le, div_inv_eq_mul, ← mul_assoc,
      ← Real.rpow_add hy, rsZeta_eq]
    ring_nf
  rw [e1] at h1
  have hMz : 0 ≤ M ^ rsZeta κ r := (Real.rpow_pos_of_pos hM _).le
  rw [ENNReal.ofReal_mul hMz]
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.ofReal_mul hMz]
  refine ENNReal.ofReal_le_ofReal ?_
  have hW := (h.rev T).dc κ ω
  have h3 : ∀ w ∈ QuantumZipper.H, fwdMapInv (drive κ B ω) T w = revMap (drive κ (revBM B T) ω) T w := fun w hw => by
    have := fwdMapInv_drive_eq_revMap_revBM κ B (t := T) T.coe_nonneg (h.c ω) (h.z ω) hw
    rwa [Real.toNNReal_coe] at this
  have h4 : deriv (fwdMapInv (drive κ B ω) T) z = deriv (revMap (drive κ (revBM B T) ω) T) z :=
    Filter.EventuallyEq.deriv_eq (eventually_of_mem (QuantumZipper.isOpen_H.mem_nhds hz) h3)
  set Z := revMap (drive κ (revBM B T) ω) T z with hZ
  have hYp : 0 < Z.im := im_pos' hW hz T.coe_nonneg
  have hYn : Z.im ≤ ‖Z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm Z)
  have hq : 1 ≤ (Z.im / ‖Z‖) ^ (-2 * r) := by
    have h5 : 0 < Z.im / ‖Z‖ := div_pos hYp (hYp.trans_le hYn)
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos h5 ((div_le_one (hYp.trans_le hYn)).2 hYn) (by linarith)
  unfold dV
  rw [h3 z hz, h4]
  split_ifs with hc
  · have h6 : 1 ≤ M ^ rsZeta κ r * Z.im ^ rsZeta κ r := by
      rw [← Real.mul_rpow hM.le hYp.le]
      refine Real.one_le_rpow ?_ hζ
      have := mul_le_mul_of_nonneg_left hc hM.le
      rwa [mul_one_div_cancel hM.ne'] at this
    have h7 : 0 ≤ ‖deriv (revMap (drive κ (revBM B T) ω) T) z‖ ^ rsLam κ r := by positivity
    calc _ = ‖deriv (revMap (drive κ (revBM B T) ω) T) z‖ ^ rsLam κ r * (1 * 1) := by ring
      _ ≤ ‖deriv (revMap (drive κ (revBM B T) ω) T) z‖ ^ rsLam κ r *
          ((M ^ rsZeta κ r * Z.im ^ rsZeta κ r) * (Z.im / ‖Z‖) ^ (-2 * r)) := by gcongr
      _ = _ := by ring
  · rw [Real.zero_rpow hlam.ne']; positivity

/-- The points of the grid. -/
def gz (M n i : ℕ) : ℂ := zp (-M + i * (1 / 2 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n)

/-- The weights of the grid. -/
def gw (M : ℕ) (a T : ℝ) (W : ℝ → ℝ) (n i : ℕ) : ℝ := (((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n * dV T M W (gz M n i)) ^ a

/-- The number of the points. -/
def gN (M n : ℕ) : ℕ := 2 * M * 2 ^ n + 1

theorem dV_nonneg (T M : ℝ) (W : ℝ → ℝ) (z : ℂ) : 0 ≤ dV T M W z := by unfold dV; split_ifs <;> positivity

theorem gz_facts (M n i : ℕ) (hi : i < gN M n) : gz M n i ∈ QuantumZipper.H ∧ (gz M n i).im = (1 / 2 : ℝ) ^ n ∧
    ‖gz M n i‖ ≤ M + 1 := by
  have h0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have h1 : ((1 / 2 : ℝ)) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have him : (gz M n i).im = (1 / 2 : ℝ) ^ n := by simp [gz, zp]
  have hre : (gz M n i).re = -M + i * (1 / 2 : ℝ) ^ n := by simp [gz, zp]
  refine ⟨show (0:ℝ) < _ by rw [him]; exact h0, him, ?_⟩
  have h2 := Complex.norm_le_abs_re_add_abs_im (gz M n i)
  rw [him, hre, abs_of_pos h0] at h2
  have h3 : (i : ℝ) * (1 / 2 : ℝ) ^ n ≤ 2 * M := by
    have h4 : (i : ℝ) ≤ 2 * M * 2 ^ n := by
      have : i ≤ 2 * M * 2 ^ n := Nat.lt_succ_iff.1 hi
      exact_mod_cast this
    calc (i : ℝ) * (1 / 2 : ℝ) ^ n ≤ 2 * M * 2 ^ n * (1 / 2 : ℝ) ^ n := by gcongr
      _ = 2 * M := by rw [mul_assoc, ← mul_pow]; norm_num
  have h5 : |-(M : ℝ) + i * (1 / 2 : ℝ) ^ n| ≤ M := abs_le.2 ⟨by nlinarith [(by positivity : (0:ℝ) ≤ i * (1 / 2 : ℝ) ^ n)], by linarith⟩
  linarith

theorem summable_poly_geom_nat (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ k * q ^ n := by
  have h1 : Summable fun n : ℕ => (n : ℝ) ^ k * q ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hq0.le])
  have h2 := ((summable_nat_add_iff 1).2 h1).mul_left q⁻¹
  refine h2.congr fun n => ?_
  push_cast
  rw [pow_succ]
  field_simp

/-- The series of the expectations. -/
theorem summable_poly_geom (a : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ a * q ^ n := by
  obtain ⟨k, hk⟩ := exists_nat_ge a
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (summable_poly_geom_nat k hq0 hq1)
  have h2 : ((n : ℝ) + 1) ^ a ≤ ((n : ℝ) + 1) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hk
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- One level of the sum of the expectations. -/
theorem level_le {M n : ℕ} {a g α R C : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    {E : ℕ → ℝ} (hE : ∀ i < gN M n, E i ≤ ((((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) ^ a) * (C * (((1 / 2 : ℝ) ^ n) ^ (-g) * R))) :
    ((1 / 2 : ℝ) ^ n) ^ α * ∑ i ∈ Finset.range (gN M n), E i ≤
      (2 * M + 1) * C * R * (((n : ℝ) + 1) ^ (2 * a) * ((1 / 2 : ℝ) ^ (α + a - g - 1)) ^ n) := by
  set y : ℝ := (1 / 2 : ℝ) ^ n with hy
  have hy0 : 0 < y := by positivity
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ∑ i ∈ Finset.range (gN M n), E i ≤ (gN M n : ℝ) * ((((n : ℝ) + 1) ^ 2 * y) ^ a * (C * (y ^ (-g) * R))) := by
    have := Finset.sum_le_card_nsmul (Finset.range (gN M n)) E _ fun i hi => hE i (Finset.mem_range.1 hi)
    rwa [Finset.card_range, nsmul_eq_mul] at this
  have h2 : (gN M n : ℝ) ≤ (2 * M + 1) * y⁻¹ := by
    have e : y⁻¹ = 2 ^ n := by rw [hy, one_div, inv_pow, inv_inv]
    have h3 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [e, gN]
    push_cast
    nlinarith
  have h4 : (((n : ℝ) + 1) ^ 2 * y) ^ a = ((n : ℝ) + 1) ^ (2 * a) * y ^ a := by
    rw [Real.mul_rpow (by positivity) hy0.le, ← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_mul hn0.le]
    norm_num
  have h5 : ((1 / 2 : ℝ) ^ (α + a - g - 1)) ^ n = y ^ α * y ^ a * y ^ (-g) * y⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast, ← hy,
      ← Real.rpow_add hy0, ← Real.rpow_add hy0, ← Real.rpow_neg_one, ← Real.rpow_add hy0]
    ring_nf
  rw [h5]
  rw [h4] at h1
  calc y ^ α * ∑ i ∈ Finset.range (gN M n), E i
      ≤ y ^ α * (((2 * M + 1) * y⁻¹) * (((n : ℝ) + 1) ^ (2 * a) * y ^ a * (C * (y ^ (-g) * R)))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) (by positivity)
    _ = _ := by ring

theorem Gb.measurable_dV (h : Gb P B) (T : ℝ≥0) (M : ℝ) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    Measurable fun ω => dV T M (drive κ B ω) z := by
  unfold dV
  exact Measurable.ite (measurableSet_le measurable_const
    (Complex.measurable_im.comp (QuantumZipper.RS.measurable_fwdMapInv_drive h.m h.c h.z κ T.coe_nonneg hz)))
    (measurable_norm_deriv_fwdMapInv h.m h.c h.z κ T.coe_nonneg hz) measurable_const

theorem Gb.measurable_gw (h : Gb P B) (T : ℝ≥0) (M : ℕ) (a : ℝ) {n i : ℕ} (hi : i < gN M n) :
    Measurable fun ω => gw M a T (drive κ B ω) n i :=
  ((h.measurable_dV T M (gz_facts M n i hi).1).const_mul _).pow_const _

/-- **The sum is finite.** -/
theorem Gb.upper_sum (h : Gb P B) (hκ : 0 < κ) (hr : 0 ≤ r) (hζ : 0 ≤ rsZeta κ r) (hlam : 0 < rsLam κ r) {α : ℝ}
    (hs : 1 < α + rsLam κ r - gg κ r) (T : ℝ≥0) {M : ℕ} (hM : 0 < M) :
    ∀ᵐ ω ∂P, ∑' n : ℕ, ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ α) *
      ∑ i ∈ Finset.range (gN M n), ENNReal.ofReal (gw M (rsLam κ r) T (drive κ B ω) n i) ≠ ∞ := by
  set a := rsLam κ r with ha
  set g := gg κ r with hg
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hm : ∀ n, Measurable fun ω => ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ α) *
      ∑ i ∈ Finset.range (gN M n), ENNReal.ofReal (gw M a T (drive κ B ω) n i) := fun n =>
    (Finset.measurable_sum _ fun i hi => (h.measurable_gw T M a (Finset.mem_range.1 hi)).ennreal_ofReal).const_mul _
  refine (ae_lt_top (Measurable.tsum hm) ?_).mono fun ω hω => hω.ne
  rw [lintegral_tsum fun n => (hm n).aemeasurable]
  set q : ℝ := (1 / 2 : ℝ) ^ (α + a - g - 1) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  set C : ℝ := (M : ℝ) ^ rsZeta κ r with hC
  have hC0 : 0 ≤ C := by positivity
  set R : ℝ := ((M : ℝ) + 1) ^ (2 * r) with hR
  have hR0 : 0 ≤ R := by positivity
  have key : ∀ n, ∫⁻ ω, ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ α) *
      ∑ i ∈ Finset.range (gN M n), ENNReal.ofReal (gw M a T (drive κ B ω) n i) ∂P ≤
      ENNReal.ofReal ((2 * M + 1) * C * R * (((n : ℝ) + 1) ^ (2 * a) * q ^ n)) := fun n => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun i hi =>
      (h.measurable_gw T M a (Finset.mem_range.1 hi)).ennreal_ofReal.aemeasurable]
    set E : ℕ → ℝ := fun i => ((((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) ^ a) * (C * (((1 / 2 : ℝ) ^ n) ^ (-g) * R)) with hE
    have h1 : ∀ i ∈ Finset.range (gN M n), ∫⁻ ω, ENNReal.ofReal (gw M a T (drive κ B ω) n i) ∂P ≤ ENNReal.ofReal (E i) := by
      intro i hi
      obtain ⟨hz, him, hnz⟩ := gz_facts M n i (Finset.mem_range.1 hi)
      have h2 := h.upper_moment hκ hr hζ hlam T hM' hz
      have e : ∀ ω, ENNReal.ofReal (gw M a T (drive κ B ω) n i) = ENNReal.ofReal ((((n : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ n) ^ a) *
          ENNReal.ofReal (dV T M (drive κ B ω) (gz M n i) ^ a) := fun ω => by
        rw [gw, Real.mul_rpow (by positivity) (dV_nonneg _ _ _ _), ENNReal.ofReal_mul (by positivity)]
      simp only [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hE, ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_right (h2.trans (ENNReal.ofReal_le_ofReal ?_)) _
      rw [him]
      have h3 : ‖gz M n i‖ ^ (2 * r) ≤ R := Real.rpow_le_rpow (norm_nonneg _) hnz (by linarith)
      gcongr
    refine (mul_le_mul_right (Finset.sum_le_sum h1) _).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (level_le hC0 hR0 fun i _ => le_rfl)
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum key)
  exact ((summable_poly_geom (2 * a) hq0 hq1).mul_left _).tsum_ofReal_ne_top

end IGBlueprint.Lib.ExtMillerWu
