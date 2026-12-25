import MoT.S07HI
import MoT.S05M6F
import MoT.S03F1
import MoT.S07HB

/-!
# S07H, file L: the tested mean and the tested kernel along one driver

`tM`, `tC` are the integrals of `mmR`, `nnR` against `φ` and `φ ⊗ φ`; the tested mean and kernel of the statement differ from them by
constants which do not depend on the time (`mean_eq`, `var_eq`), as `φ` has mass zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal Real

namespace MoT.S07H

attribute [local irreducible] fl lq

variable {u : ℝ → ℝ} {ρ : ℝ}

theorem cont_log {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f) (h1 : ∀ x, ‖f x‖ < 1) :
    Continuous fun x => Real.log ‖1 - f x‖ :=
  (continuous_const.sub hf).norm.log fun x => norm_ne_zero_iff.2 (one_sub_ne (h1 x))

theorem norm_fl_pr (hu : Continuous u) (h0 : 0 < ρ) (h1 : ρ < 1) (t : ℝ) (z : ℂ) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖fl u t (pr ρ z) * a‖ < 1 :=
  (norm_fl_mul_le hu h1 (norm_pr_le h0 z) ha t).trans_lt h1

theorem norm_star_fl (hu : Continuous u) (h0 : 0 < ρ) (h1 : ρ < 1) (t : ℝ) (z : ℂ) : ‖star (fl u t (pr ρ z))‖ ≤ 1 := by
  rw [norm_star]; exact (mem_D.1 (fl_mem hu (pr_mem h0 h1 z) t).1).le

theorem pr_zero (ρ : ℝ) : pr ρ 0 = 0 := by unfold pr; simp

theorem cont_fl_z (hu : Continuous u) (h0 : 0 < ρ) (h1 : ρ < 1) (t : ℝ) : Continuous fun z => fl u t (pr ρ z) :=
  (continuous_fl_pr hu h0 h1).comp (continuous_const.prodMk continuous_id)

theorem cont_lq0 (hu : Continuous u) (h0 : 0 < ρ) (h1 : ρ < 1) (t : ℝ) : Continuous fun z => (lq u t (pr ρ z) 0).re := by
  have h := (continuous_lq_pr hu h0 h1 t).comp (continuous_id.prodMk (continuous_const (y := (0 : ℂ))))
  have e : (fun z => (lq u t (pr ρ z) 0).re) = fun z => (lq u t (pr ρ (id z)) (pr ρ 0)).re := by simp only [pr_zero, id]
  rw [e]
  exact Complex.continuous_re.comp h

theorem cont_mmR (γ r : ℝ) (hu : Continuous u) (h0 : 0 < ρ) (h1 : ρ < 1) (b t : ℝ) : Continuous fun z => mmR γ r u b t (pr ρ z) := by
  have hf := cont_fl_z hu h0 h1 t
  have a1 := cont_log (f := fun z => xr u t (pr ρ z)) (hf.mul continuous_const) (norm_xr_pr hu h0 h1 t)
  have a2 := cont_log (f := fun z => fl u t (pr ρ z) * cis (-b)) (hf.mul continuous_const)
    fun z => norm_fl_pr hu h0 h1 t z (Lib.norm_cis _).le
  have a3 := cont_lq0 hu h0 h1 t
  have a4 := Complex.continuous_re.comp ((continuous_lq_pr hu h0 h1 t).comp (continuous_id.prodMk continuous_id))
  simp only [Function.comp_def, id] at a4
  unfold mmR
  fun_prop

theorem cont_nnR (hu : Continuous u) (h0 : 0 < ρ) (h1 : ρ < 1) (t : ℝ) : Continuous fun p : ℂ × ℂ => nnR u t (pr ρ p.1) (pr ρ p.2) := by
  have hf := cont_fl_z hu h0 h1 t
  have a2 := cont_log (f := fun p : ℂ × ℂ => fl u t (pr ρ p.1) * star (fl u t (pr ρ p.2)))
    ((hf.comp continuous_fst).mul (continuous_star.comp (hf.comp continuous_snd)))
    fun p => norm_fl_pr hu h0 h1 t _ (norm_star_fl hu h0 h1 t _)
  have a3 := (cont_lq0 hu h0 h1 t).comp (continuous_fst (Y := ℂ))
  have a5 := (cont_lq0 hu h0 h1 t).comp (continuous_snd (X := ℂ))
  have a4 := Complex.continuous_re.comp (continuous_lq_pr hu h0 h1 t)
  simp only [Function.comp_def] at a3 a4 a5
  unfold nnR
  fun_prop

/-- The mean tested, without its fixed singularity. -/
def tM (γ r : ℝ) (ρ : ℝ) (φ : ℂ → ℝ) (u : ℝ → ℝ) (b t : ℝ) : ℝ := ∫ z, φ z * mmR γ r u b t (pr ρ z)

/-- The kernel tested, without its fixed singularity. -/
def tC (ρ : ℝ) (φ : ℂ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ p : ℂ × ℂ, φ p.1 * φ p.2 * nnR u t (pr ρ p.1) (pr ρ p.2) ∂(volume.prod volume)

theorem int_bdd {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] {μ : Measure X}
    {φ f : X → ℝ} (hφ : Integrable φ μ) (hf : Continuous f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) : Integrable (fun x => φ x * f x) μ :=
  hφ.mul_bdd (c := K) hf.aestronglyMeasurable (Eventually.of_forall hK)

variable {φ : Test dWin}

theorem exists_radius (φ : Test dWin) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ z, φ z ≠ 0 → ‖z‖ ≤ ρ := by
  have h : tsupport φ ⊆ Metric.ball 0 1 := φ.tsupport_subset.trans points_dWin.le
  obtain ⟨ρ, hρ, h2⟩ := exists_pos_lt_subset_ball one_pos (isClosed_tsupport _) h
  exact ⟨ρ, hρ.1, hρ.2, fun z hz => (mem_ball_zero_iff.1 (h2 (subset_tsupport _ hz))).le⟩

theorem int_mm (γ r : ℝ) (hu : Continuous u) (h0 : 0 < ρ) (h1 : ρ < 1) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable fun z => φ z * mmR γ r u b t (pr ρ z) :=
  int_bdd (S03F1.integrable_test φ) (cont_mmR γ r hu h0 h1 b t) fun z => abs_mmR_le hu h1 (norm_pr_le h0 z) b ht le_rfl

theorem int_nn (hu : Continuous u) (h0 : 0 < ρ) (h1 : ρ < 1) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : ℂ × ℂ => φ p.1 * φ p.2 * nnR u t (pr ρ p.1) (pr ρ p.2)) (volume.prod volume) :=
  int_bdd ((S03F1.integrable_test φ).mul_prod (S03F1.integrable_test φ)) (cont_nnR hu h0 h1 t)
    fun p => abs_nnR_le hu h1 (norm_pr_le h0 _) (norm_pr_le h0 _) ht le_rfl

theorem log_sub_cis (x : ℂ) (θ : ℝ) : Real.log ‖x - cis θ‖ = Real.log ‖1 - x * cis (-θ)‖ := by
  have e : cis θ * cis (-θ) = 1 := by rw [Lib.cis_mul_cis, add_neg_cancel]; simp [cis]
  have : x - cis θ = -(cis θ * (1 - x * cis (-θ))) := by linear_combination (-x) * e
  rw [this, norm_neg, norm_mul, Lib.norm_cis, one_mul]

/-- **The tested mean.** -/
theorem mean_eq (γ r : ℝ) (hu : Continuous u) (h0 : 0 < ρ) (h1 : ρ < 1) (hs : ∀ z, φ z ≠ 0 → ‖z‖ ≤ ρ) (hφ : ∫ z, φ z = 0) (b : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ z, (Anc6.Frame.disk.mean γ r (cis (u t)) (cis b) (fl u t z) + corr γ (fl u t) z) * φ z =
      tM γ r ρ φ u b t + al γ r * ∫ z, S03F1.kerC 0 z * φ z := by
  have hi := S03F1.integrable_test φ
  have e : (fun z => (Anc6.Frame.disk.mean γ r (cis (u t)) (cis b) (fl u t z) + corr γ (fl u t) z) * φ z) =ᵐ[volume] fun z =>
      (φ z * mmR γ r u b t (pr ρ z) + (1 - r / 2) / γ * t * φ z) + al γ r * (S03F1.kerC 0 z * φ z) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((countable_singleton (0 : ℂ)).measure_zero volume)] with z hz
    by_cases hz0 : φ z = 0
    · simp [hz0]
    have hzρ := hs z hz0
    have hzD := mem_D.2 (hzρ.trans_lt h1)
    have hne : z ≠ 0 := hz
    have hl : Real.log ‖fl u t z‖ = Real.log ‖z‖ + (lq u t z 0).re := by
      rw [fl_eq hu hzD ht, norm_mul, Complex.norm_exp, Real.log_mul (norm_ne_zero_iff.2 hne) (Real.exp_pos _).ne', Real.log_exp]
    have hd : Real.log ‖deriv (fl u t) z‖ = (lq u t z z).re := by
      rw [(hasDerivAt_fl hu hzD ht).deriv, Complex.norm_exp, Real.log_exp]
    have hk : S03F1.kerC 0 z = -Real.log ‖z‖ := by rw [S03F1.kerC, zero_sub, norm_neg]
    rw [pr_eq h0 hzρ, hk, corr, hd, mmR]
    simp only [Anc6.Frame.mean]
    rw [hl, log_sub_cis, log_sub_cis, xr, al]
    ring
  have i1 := int_mm (φ := φ) γ r hu h0 h1 b ht
  have i2 := hi.const_mul ((1 - r / 2) / γ * t)
  have i3 : Integrable fun z => φ z * mmR γ r u b t (pr ρ z) + (1 - r / 2) / γ * t * φ z := i1.add i2
  rw [integral_congr_ae e, integral_add i3 ((S03F1.integrable_one 0 φ).const_mul _), integral_add i1 i2, integral_const_mul,
    integral_const_mul, hφ, mul_zero, add_zero]
  rfl

/-- **The tested kernel.** -/
theorem var_eq (hu : Continuous u) (h0 : 0 < ρ) (h1 : ρ < 1) (hs : ∀ z, φ z ≠ 0 → ‖z‖ ≤ ρ) (hφ : ∫ z, φ z = 0) {t : ℝ} (ht : 0 ≤ t) :
    S03F1.pair (fun z z' => S03F1.kerD (fl u t z) (fl u t z')) φ φ = tC ρ φ u t + S03F1.pair S03F1.kerC φ φ := by
  have hi := S03F1.integrable_test φ
  have hK := (S03F1.ker_kerC dWin).int φ φ
  let A (z : ℂ) : ℝ := φ z * ((lq u t (pr ρ z) 0).re + t / 2)
  have hA : Integrable A := by
    refine int_bdd (K := (2 / ((1 - ρ) * (1 - ρ)) + 1) * t + |t / 2|) hi ((cont_lq0 hu h0 h1 t).add continuous_const) fun z => ?_
    have h3 := norm_lq_le hu h1 (norm_pr_le h0 z) (by simpa using h0.le : ‖(0 : ℂ)‖ ≤ ρ) t
    rw [abs_of_nonneg ht] at h3
    exact (abs_add_le _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans h3) le_rfl)
  let G (p : ℂ × ℂ) : ℝ := (S03F1.kerC p.1 p.2 * φ p.1 * φ p.2 + φ p.1 * φ p.2 * nnR u t (pr ρ p.1) (pr ρ p.2)) - (A p.1 * φ p.2 + φ p.1 * A p.2)
  have i1 := hA.mul_prod hi
  have i2 := hi.mul_prod hA
  have i3 := int_nn (φ := φ) hu h0 h1 ht
  have hG : Integrable G (volume.prod volume) := (hK.add i3).sub (i1.add i2)
  have e : S03F1.pair (fun z z' => S03F1.kerD (fl u t z) (fl u t z')) φ φ = ∫ z, ∫ w, G (z, w) := by
    unfold S03F1.pair
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((countable_singleton z).measure_zero volume)] with w hw
    have hne : z ≠ w := fun h => hw h.symm
    by_cases hz0 : φ z = 0
    · simp [G, A, hz0]
    by_cases hw0 : φ w = 0
    · simp [G, A, hw0]
    have hzD := mem_D.2 ((hs z hz0).trans_lt h1)
    have hwD := mem_D.2 ((hs w hw0).trans_lt h1)
    have hl : Real.log ‖fl u t z - fl u t w‖ = Real.log ‖z - w‖ + (lq u t z w).re := by
      rw [fl_sub hu hzD hwD ht, norm_mul, Complex.norm_exp, Real.log_mul (norm_ne_zero_iff.2 (sub_ne_zero.2 hne)) (Real.exp_pos _).ne',
        Real.log_exp]
    simp only [G, A, pr_eq h0 (hs z hz0), pr_eq h0 (hs w hw0), S03F1.kerD, S03F1.kerC, nnR, hl]
    ring
  have e1 : ∫ p, G p ∂(volume.prod volume) = _ := integral_sub (hK.add i3) (i1.add i2)
  have e2 := integral_add hK i3
  have e3 := integral_add i1 i2
  rw [e, ← integral_prod _ hG, e1, e2, e3, integral_prod_mul A φ, integral_prod_mul (φ : ℂ → ℝ) A, hφ, mul_zero, zero_mul, add_zero, sub_zero, S03F1.pair,
    ← integral_prod _ hK, tC, add_comm]

/-- The pulled back free kernel is nonnegative on tests of mass zero. -/
theorem pair_nonneg {f : ℂ → ℂ} (hf : Conf f dWin dWin) (hφ : ∫ z, φ z = 0) :
    0 ≤ S03F1.pair (fun z z' => S03F1.kerD (f z) (f z')) φ φ := by
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  rw [← S05M6.pair_comp S03F1.kerD hf hψ]
  obtain ⟨P, hP⟩ := S03F1.exists_free .disk
  refine ((S03F1.isFree_iff_gau.1 hP).law S03F1.ker_kerD (φ := ψ) ?_).1
  have := hψ.integral hf.diff hf.inj hf.maps fun _ => 1
  simpa [S03F1.mem_neutral, hφ] using this

theorem tC_nonneg (hu : Continuous u) (h0 : 0 < ρ) (h1 : ρ < 1) (hs : ∀ z, φ z ≠ 0 → ‖z‖ ≤ ρ) (hφ : ∫ z, φ z = 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ tC ρ φ u t + S03F1.pair S03F1.kerC φ φ :=
  var_eq hu h0 h1 hs hφ ht ▸ pair_nonneg (conf_fl hu ht) hφ

/-- `L¹` norm of `φ ⊗ φ`. -/
def n2 (φ : ℂ → ℝ) : ℝ := ∫ p : ℂ × ℂ, ‖φ p.1 * φ p.2‖ ∂(volume.prod volume)

theorem tC_lip (hu : Continuous u) (h0 : 0 < ρ) (h1 : ρ < 1) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |tC ρ φ u t - tC ρ φ u s| ≤ n2 φ * (2 / (1 - ρ) * (2 / (1 - ρ))) * |t - s| := by
  have hi := (S03F1.integrable_test φ).mul_prod (S03F1.integrable_test φ)
  rw [tC, tC, ← integral_sub (int_nn hu h0 h1 ht) (int_nn hu h0 h1 hs), n2, mul_assoc, ← integral_mul_const]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.norm.mul_const _) (Eventually.of_forall fun p => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (nnR_lip hu h1 (norm_pr_le h0 _) (norm_pr_le h0 _) hs ht) (norm_nonneg _)

theorem tM_le (γ r : ℝ) (hu : Continuous u) (h0 : 0 < ρ) (h1 : ρ < 1) (b : ℝ) {t L : ℝ} (ht : 0 ≤ t) (htL : t ≤ L) :
    |tM γ r ρ φ u b t| ≤ ∫ z, ‖φ z‖ * Km γ r ρ L := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((S03F1.integrable_test φ).norm.mul_const _) (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (abs_mmR_le hu h1 (norm_pr_le h0 z) b ht htL) (norm_nonneg _)

/-- Continuity in the time. -/
theorem cont_tM (γ r : ℝ) (hu : Continuous u) (h0 : 0 < ρ) (h1 : ρ < 1) {b : ℝ → ℝ} (hb : Continuous b) (L : ℝ≥0) :
    Continuous fun t : ℝ≥0 => tM γ r ρ φ u (b (min t L : ℝ≥0)) (min t L : ℝ≥0) := by
  have hm : Continuous fun t : ℝ≥0 => ((min t L : ℝ≥0) : ℝ) := by fun_prop
  unfold tM
  refine continuous_of_dominated (bound := fun z => ‖φ z‖ * Km γ r ρ L)
    (fun t => (int_mm γ r hu h0 h1 _ (NNReal.coe_nonneg _)).aestronglyMeasurable) (fun t => Eventually.of_forall fun z => ?_)
    ((S03F1.integrable_test φ).norm.mul_const _) (Eventually.of_forall fun z => continuous_const.mul ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (abs_mmR_le hu h1 (norm_pr_le h0 z) _ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (min_le_right _ _)))
      (norm_nonneg _)
  · have hzD := pr_mem h0 h1 z
    have hc : Continuous fun t : ℝ => mmR γ r u (b t) t (pr ρ z) := by
      have a0 : Continuous cis := by unfold cis; fun_prop
      have a1 := cont_log (f := fun t => xr u t (pr ρ z)) (continuous_xr hu hzD) fun t => norm_xr_pr hu h0 h1 t z
      have a2 := cont_log (f := fun t => fl u t (pr ρ z) * cis (-b t)) ((continuous_fl hu hzD).mul (a0.comp hb.neg))
        fun t => norm_fl_pr hu h0 h1 t z (Lib.norm_cis _).le
      have hq {a c : ℂ} (ha : a ∈ D) (hc : c ∈ D) : Continuous fun t => (lq u t a c).re :=
        Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun t => (lq_deriv hu ha hc t).continuousAt)
      have a3 := hq hzD (mem_D.2 (by simp) : (0 : ℂ) ∈ D)
      have a4 := hq hzD hzD
      unfold mmR
      fun_prop
    exact hc.comp hm

end MoT.S07H
