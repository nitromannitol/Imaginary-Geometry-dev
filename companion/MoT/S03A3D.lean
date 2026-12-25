import LQGMetric.Papers.CONF.S3D127A1
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N76_1FinRefl
import MoT.S03A3C

/-!
# A3, part D: the zero boundary field

Sobolev's inequality `‖v‖₁₆ ≤ C ‖∇v‖₂` in a bounded open set gives `Var (Z, ρ) ≤ C M² s^{15/4}` for a test
`ρ` with `|ρ| ≤ M` on a disk of radius `s` (`var_le`). So the smoothed field at scale `s` has eighth moment
at most `C / s`, and the weighted sum `NF` of the integrals of the eighth powers has finite mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace IGBlueprint
open Metric (closedBall mem_closedBall ball infDist)
open scoped ENNReal NNReal

namespace MoT.S03A3

open LQGMetric

variable {U : Window}

theorem eLpNorm_restr {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} {s : Set ℂ} (h : ∀ x ∉ s, f x = 0)
    (p : ℝ≥0∞) : eLpNorm f p (volume.restrict s) = eLpNorm f p volume :=
  eLpNorm_restrict_eq_of_support_subset fun x hx => by_contra fun h' => hx (h x h')

/-- Sobolev's inequality on a bounded open set. -/
theorem sobolev (hU : Bornology.IsBounded (points U)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ QuantumZipper.zeroSpace (U : Set ℂ),
      eLpNorm v 16 volume ≤ ENNReal.ofReal (C * √(QuantumZipper.dirichletEnergyOn (U : Set ℂ) v)) := by
  set c₁ : ℝ≥0 := eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure ℂ) (points U) (16 / 9 : ℝ≥0) (16 : ℝ≥0)
  set c₂ : ℝ≥0∞ := (volume (points U)) ^ (1 / ((16 / 9 : ℝ≥0) : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hc₂ : c₂ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hU.measure_lt_top.ne
  refine ⟨c₁ * c₂.toReal * √(2 * Real.pi), by positivity, fun v hv => ?_⟩
  have hsub : tsupport v ⊆ points U := hv.2.2
  have h1 := eLpNorm_le_eLpNorm_fderiv_of_le (μ := (volume : Measure ℂ)) (F := ℝ) (u := v)
    (s := points U) (p := (16 / 9 : ℝ≥0)) (q := (16 : ℝ≥0)) (hv.1.of_le (by simp))
    ((subset_tsupport v).trans hsub) (by rw [← NNReal.coe_le_coe]; norm_num)
    (by rw [Complex.finrank_real_complex, ← NNReal.coe_lt_coe]; norm_num)
    (by rw [Complex.finrank_real_complex]; norm_num) hU
  have hfc : Continuous (fderiv ℝ v) := hv.1.continuous_fderiv (by simp)
  have hfs : HasCompactSupport (fderiv ℝ v) := hv.2.1.fderiv ℝ
  have hfsub : ∀ x ∉ points U, fderiv ℝ v x = 0 := fun x hx => by
    by_contra h
    exact hx (hsub (support_fderiv_subset ℝ h))
  have h2 : eLpNorm (fderiv ℝ v) ((16 / 9 : ℝ≥0) : ℝ≥0∞) volume ≤ eLpNorm (fderiv ℝ v) 2 volume * c₂ := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (points U))
      (p := ((16 / 9 : ℝ≥0) : ℝ≥0∞)) (q := 2) (f := fderiv ℝ v)
      (by rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num, ENNReal.coe_le_coe,
            ← NNReal.coe_le_coe]; norm_num) hfc.aestronglyMeasurable
    rwa [eLpNorm_restr hfsub, eLpNorm_restr hfsub, Measure.restrict_apply_univ] at this
  have hE : ∫ z, ‖fderiv ℝ v z‖ ^ 2 = 2 * Real.pi * QuantumZipper.dirichletEnergyOn (U : Set ℂ) v := by
    have h6 := MarkovZB.gradEnergy_eq_dirichletEnergyOn (U := U) hv
    rw [← h6, gradEnergy, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have h3 : eLpNorm (fderiv ℝ v) 2 volume =
      ENNReal.ofReal (√(2 * Real.pi) * √(QuantumZipper.dirichletEnergyOn (U : Set ℂ) v)) := by
    rw [(hfc.memLp_of_hasCompactSupport hfs).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ← Real.sqrt_mul (by positivity), ← hE, Real.sqrt_eq_rpow]
    norm_num
  have h4 : eLpNorm v 16 volume ≤ c₁ * (eLpNorm (fderiv ℝ v) 2 volume * c₂) := by
    refine le_trans ?_ (h1.trans ?_)
    · exact le_of_eq (by norm_num)
    · gcongr
  refine h4.trans (le_of_eq ?_)
  rw [h3, ← ENNReal.ofReal_toReal hc₂, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  ring

/-- Variance of a test on a disk of radius `b⁴`. -/
theorem var_le (hU : Bornology.IsBounded (points U)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : Test U) (y : ℂ) (b M : ℝ), 0 < b → 0 ≤ M → (∀ x, |ρ x| ≤ M) →
      (∀ x, b ^ 4 < ‖x - y‖ → ρ x = 0) →
      QuantumZipper.zeroGFFTestCov (U : Set ℂ) ρ ρ ≤ C * M ^ 2 * b ^ 15 := by
  obtain ⟨S, hS0, hS⟩ := sobolev hU
  refine ⟨S ^ 2 * Real.pi ^ (15 / 8 : ℝ), by positivity, fun ρ y b M hb hM hρ hρ0 => ?_⟩
  refine InteractingSLE.Sobolev.zeroGFFTestCov_le_of_forall (zbAdmissible_of_isBounded hU)
    (by positivity) fun v hv => ?_
  set E := QuantumZipper.dirichletEnergyOn (U : Set ℂ) v
  have hE0 : 0 ≤ E := by
    have h6 := MarkovZB.gradEnergy_eq_dirichletEnergyOn (U := U) hv
    rw [show E = _ from h6.symm, gradEnergy]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  set D := closedBall y (b ^ 4)
  have hvc : Continuous v := hv.1.continuous
  have hvi : Integrable v := hvc.integrable_of_hasCompactSupport hv.2.1
  have h1 : |∫ x, v x * ρ x| ≤ M * ∫ x in D, |v x| := by
    rw [← integral_const_mul, ← integral_indicator Metric.isClosed_closedBall.measurableSet,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_indicator_iff
      Metric.isClosed_closedBall.measurableSet).2 (hvi.abs.integrableOn.const_mul M))
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hρ x) (abs_nonneg _)
    · rw [indicator_of_notMem hx, hρ0 x (by simpa [D, mem_closedBall, dist_eq_norm] using hx)]
      simp
  have hvol : volume D = ENNReal.ofReal (Real.pi * b ^ 8) := by
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity), mul_comm,
      ENNReal.ofReal_mul Real.pi_pos.le, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    congr 2; ring
  have h2 : ∫ x in D, |v x| ≤ S * √E * (Real.pi * b ^ 8) ^ (15 / 16 : ℝ) := by
    have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict D) (p := 1) (q := 16)
      (f := v) (by norm_num) hvc.aestronglyMeasurable
    rw [Measure.restrict_apply_univ, hvol, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at h3
    have h4 := h3.trans (mul_le_mul_left ((eLpNorm_mono_measure v Measure.restrict_le_self).trans (hS v hv)) _)
    rw [← ENNReal.ofReal_mul (by positivity), eLpNorm_one_eq_lintegral_enorm] at h4
    have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h4
    rw [← integral_norm_eq_lintegral_enorm hvc.aestronglyMeasurable, ENNReal.toReal_ofReal (by positivity)] at h5
    refine (le_of_eq ?_).trans (h5.trans (le_of_eq ?_))
    · rfl
    · norm_num [E]
  have h0 : 0 ≤ ∫ x in D, |v x| := integral_nonneg fun _ => abs_nonneg _
  calc (∫ x, v x * ρ x) ^ 2 = |∫ x, v x * ρ x| ^ 2 := (sq_abs _).symm
    _ ≤ (M * (S * √E * (Real.pi * b ^ 8) ^ (15 / 16 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (h1.trans (mul_le_mul_of_nonneg_left h2 hM)) 2
    _ = M ^ 2 * S ^ 2 * √E ^ 2 * ((Real.pi * b ^ 8) ^ (15 / 16 : ℝ)) ^ 2 := by ring
    _ = M ^ 2 * S ^ 2 * E * (Real.pi ^ (15 / 8 : ℝ) * b ^ 15) := by
        rw [Real.sq_sqrt hE0, ← Real.rpow_natCast ((Real.pi * b ^ 8) ^ (15 / 16 : ℝ)) 2,
          ← Real.rpow_mul (by positivity), Real.mul_rpow Real.pi_pos.le (by positivity),
          ← Real.rpow_natCast b 8, ← Real.rpow_mul hb.le, ← Real.rpow_natCast b 15]
        norm_num
    _ = _ := by ring

/-! ## The weighted eighth moments -/

/-- `∑ₖ sc k ² ∫ |T_k|⁸` -/
def NF (hU : Bornology.IsBounded (points U)) (T : Fld U) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (sc k ^ 2) * ∫⁻ y, ENNReal.ofReal (T (sm hU (sc_pos k) y) ^ 8)

theorem NF_meas (hU : Bornology.IsBounded (points U)) : Measurable (NF hU) := by
  unfold NF
  refine Measurable.tsum fun k => Measurable.const_mul ?_ _
  exact Measurable.lintegral_prod_right' (f := fun p : Fld U × ℂ =>
    ENNReal.ofReal (p.1 (sm hU (sc_pos k) p.2) ^ 8)) ((sm_meas hU (sc_pos k)).pow_const 8).ennreal_ofReal

theorem unif_of_NF (hU : Bornology.IsBounded (points U)) {T : Fld U} (h : NF hU T ≠ ∞) :
    UnifTest U T := by
  refine unif_of_moments hU T (B := (NF hU T).toReal) fun k => ?_
  have h1 : ENNReal.ofReal (sc k ^ 2) * ∫⁻ y, ENNReal.ofReal (T (sm hU (sc_pos k) y) ^ 8) ≤ NF hU T :=
    ENNReal.le_tsum (f := fun k => ENNReal.ofReal (sc k ^ 2) *
      ∫⁻ y, ENNReal.ofReal (T (sm hU (sc_pos k) y) ^ 8)) k
  have h2 := ENNReal.toReal_mono h h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h2
  have h3 : Continuous fun y => T (sm hU (sc_pos k) y) ^ 8 := (X_cont hU T (sc_pos k)).pow 8
  rwa [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => by positivity)
    h3.aestronglyMeasurable]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- eighth moment of a pairing -/
theorem eighth {Z : Ω → Fld U} (hZ : IsZeroBoundaryGFF U Z P) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ρ : Test U, ∫⁻ ω, ENNReal.ofReal (Z ω ρ ^ 8) ∂P ≤
      ENNReal.ofReal (c * QuantumZipper.zeroGFFTestCov (U : Set ℂ) ρ ρ ^ 4) := by
  have := hZ.process.gaussian.isProbabilityMeasure
  refine ⟨QuantumZipper.gaussianAbsMoment 8, ?_, fun ρ => ?_⟩
  · exact integral_nonneg fun _ => by positivity
  have hm : Measurable fun ω => Z ω ρ := hZ.process.measurable ρ
  have h1 := (hZ.process.gaussian.hasGaussianLaw_eval ρ).map_eq_gaussianReal
  have h2 : ∫ ω, Z ω ρ ∂P = 0 := hZ.process.centered ρ
  have h3 : Var[fun ω => Z ω ρ; P] = QuantumZipper.zeroGFFTestCov (U : Set ℂ) ρ ρ := by
    rw [← covariance_self hm.aemeasurable]; exact hZ.process.covariance_eq ρ ρ
  have h4 : HasLaw (fun ω => Z ω ρ) (gaussianReal 0 (Var[fun ω => Z ω ρ; P]).toNNReal) P :=
    ⟨hm.aemeasurable, by rw [← h2]; exact h1⟩
  have h5 := LQGMetric.CONF.ZBM.HeatA.integral_abs_pow_le_of_hasLaw h4 8
  have h6 := LQGMetric.CONF.ZBM.HeatA.integrable_abs_pow_of_hasLaw h4 8
  rw [Real.coe_toNNReal _ (variance_nonneg _ _), h3] at h5
  have e : ∀ ω, Z ω ρ ^ 8 = |Z ω ρ| ^ 8 := fun ω => by rw [← abs_pow, abs_of_nonneg (by positivity)]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal h6 (Eventually.of_forall fun _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal (h5.trans (le_of_eq ?_))
  rw [← Real.rpow_natCast (QuantumZipper.zeroGFFTestCov (U : Set ℂ) ρ ρ) 4]
  norm_num

theorem NF_mean (hU : Bornology.IsBounded (points U)) {Z : Ω → Fld U} (hZ : IsZeroBoundaryGFF U Z P) :
    ∫⁻ ω, NF hU (Z ω) ∂P ≠ ∞ := by
  have := hZ.process.gaussian.isProbabilityMeasure
  obtain ⟨c, hc0, hc⟩ := eighth hZ
  obtain ⟨C, hC0, hC⟩ := var_le hU
  obtain ⟨m, hm0, hm⟩ := mol_le
  set A : ℝ := c * (C * m ^ 2) ^ 4 with hA
  have hjm : ∀ k, Measurable fun p : Ω × ℂ => ENNReal.ofReal (Z p.1 (sm hU (sc_pos k) p.2) ^ 8) := fun k =>
    (((sm_meas hU (sc_pos k)).comp ((hZ.measurable.comp measurable_fst).prodMk measurable_snd)).pow_const
      8).ennreal_ofReal
  have hpt : ∀ k y, ∫⁻ ω, ENNReal.ofReal (Z ω (sm hU (sc_pos k) y) ^ 8) ∂P ≤
      (points U).indicator (fun _ => ENNReal.ofReal (A * (bk k ^ 4)⁻¹)) y := by
    intro k y
    have hb := bk_pos k
    by_cases hy : y ∈ points U
    · rw [indicator_of_mem hy]
      refine (hc _).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 := hC (sm hU (sc_pos k) y) y (bk k) (m * (sc k ^ 2)⁻¹) hb
        (mul_nonneg hm0.le (inv_nonneg.2 (sq_nonneg _))) (fun x => by
          rw [sm_apply, abs_mul, abs_of_nonneg (cut_nonneg _ _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le _ _)).trans (hm _ _))
        (fun x hx => by rw [sm_apply, mol_zero (sc_pos k) hx, mul_zero])
      have h0 : 0 ≤ QuantumZipper.zeroGFFTestCov (U : Set ℂ) (sm hU (sc_pos k) y) (sm hU (sc_pos k) y) :=
        zeroGFFTestCov_self_nonneg (zbAdmissible_of_isBounded hU) _
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 4) hc0).trans (le_of_eq ?_)
      rw [hA]; unfold sc; field_simp
    · rw [indicator_of_notMem hy, sm_zero hU (sc_pos k) hy]
      simp
  have hk : ∀ k, ∫⁻ ω, (ENNReal.ofReal (sc k ^ 2) *
      ∫⁻ y, ENNReal.ofReal (Z ω (sm hU (sc_pos k) y) ^ 8)) ∂P ≤
      ENNReal.ofReal A * volume (points U) * ENNReal.ofReal (1 / 16) ^ k := by
    intro k
    have hb := bk_pos k
    rw [lintegral_const_mul _ (hjm k).lintegral_prod_right', lintegral_lintegral_swap (hjm k).aemeasurable]
    refine (mul_le_mul_right (lintegral_mono (hpt k)) _).trans (le_of_eq ?_)
    have hUm : MeasurableSet (points U) := U.isOpen.measurableSet
    have hA0 : 0 ≤ A := by positivity
    have e : sc k ^ 2 * (A * (bk k ^ 4)⁻¹) = A * (1 / 16) ^ k := by
      have : (1 / 16 : ℝ) ^ k = bk k ^ 4 := by
        unfold bk; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this]; unfold sc; field_simp
    rw [lintegral_indicator hUm, setLIntegral_const, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), e,
      ENNReal.ofReal_mul hA0, ENNReal.ofReal_pow (by norm_num), mul_right_comm]
  unfold NF
  rw [lintegral_tsum fun k => ((hjm k).lintegral_prod_right'.const_mul _).aemeasurable]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hk)
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU.measure_lt_top.ne) ?_
  rw [ENNReal.tsum_geometric]
  refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
  rw [ENNReal.ofReal_lt_one]; norm_num

/-- Almost surely `NF` is finite. -/
theorem NF_ae (hU : Bornology.IsBounded (points U)) {Z : Ω → Fld U} (hZ : IsZeroBoundaryGFF U Z P) :
    ∀ᵐ ω ∂P, NF hU (Z ω) ≠ ∞ :=
  (ae_lt_top ((NF_meas hU).comp hZ.measurable) (NF_mean hU hZ)).mono fun _ h => h.ne

theorem uniform_test_aux (hU : Bornology.IsBounded (points U)) {Z : Ω → Fld U}
    (hZ : IsZeroBoundaryGFF U Z P) : ∀ᵐ ω ∂P, UnifTest U (Z ω) :=
  (NF_ae hU hZ).mono fun _ h => unif_of_NF hU h

end MoT.S03A3
