import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib

/-!
# A3, part A: smoothing a distribution

`mol s` is a round smooth probability density on the disk of radius `s`, `mol s x = s⁻² mol 1 (x/s)`.
`sm hU hs y` is the test `mol s (· - y)`, cut off near the boundary of `U`; `y ↦ T (sm hU hs y)` is the
smoothed field at scale `s`. `cv ψ s = ψ * mol s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace IGBlueprint
open Metric (closedBall mem_closedBall ball infDist)
open LQGMetric LQGMetric.MarkovWeyl3 LQGMetric.MarkovWeyl2 LQGMetric.MarkovWeyl
open scoped Distributions Convolution

namespace MoT.S03A3

/-! ## The mollifier -/

def mol (s : ℝ) (x : ℂ) : ℝ := (s ^ 2)⁻¹ * rbump 1 (s⁻¹ • x)

theorem mol_contDiff (s : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mol s) :=
  contDiff_const.mul ((contDiff_rbump 1).comp (contDiff_const_smul s⁻¹))

theorem mol_cont (s : ℝ) : Continuous (mol s) := (mol_contDiff s).continuous

theorem mol_nonneg (s : ℝ) (x : ℂ) : 0 ≤ mol s x :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg s)) (rbump_nonneg _ _)

theorem mol_zero {s : ℝ} (hs : 0 < s) {x : ℂ} (hx : s < ‖x‖) : mol s x = 0 := by
  rw [mol, rbump_eq_zero zero_le_one, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), ← div_eq_inv_mul, one_lt_div hs]
  exact hx

theorem mol_supp {s : ℝ} (hs : 0 < s) : HasCompactSupport (mol s) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) s) fun x hx =>
    mol_zero hs (by simpa [mem_closedBall, dist_zero_right] using hx)

theorem mol_int {s : ℝ} (hs : 0 < s) : Integrable (mol s) :=
  (mol_cont s).integrable_of_hasCompactSupport (mol_supp hs)

theorem integral_mol {s : ℝ} (hs : 0 < s) : ∫ x, mol s x = 1 := by
  have h := Measure.integral_comp_smul (volume : Measure ℂ) (rbump 1) s⁻¹
  rw [Complex.finrank_real_complex, integral_rbump one_pos] at h
  unfold mol
  rw [integral_const_mul, h, smul_eq_mul, mul_one, abs_of_pos (by positivity)]
  field_simp

theorem mol_le : ∃ C : ℝ, 0 < C ∧ ∀ s x, |mol s x| ≤ C * (s ^ 2)⁻¹ := by
  obtain ⟨C, hC⟩ := (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun x hx =>
    rbump_eq_zero zero_le_one (by simpa [mem_closedBall, dist_zero_right] using hx)).exists_bound_of_continuous
      (continuous_rbump 1)
  refine ⟨max C 1, by positivity, fun s x => ?_⟩
  have h := (hC (s⁻¹ • x)).trans (le_max_left C 1)
  rw [Real.norm_eq_abs] at h
  rw [mol, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg s)), mul_comm]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.2 (sq_nonneg s))

/-! ## The cut-off tests -/

variable {U : Window}

def cut (U : Window) (s : ℝ) (y : ℂ) : ℝ := min 1 (max 0 (infDist y (points U)ᶜ / s - 2))

theorem cut_cont (s : ℝ) : Continuous (cut U s) := by
  unfold cut
  exact continuous_const.min (continuous_const.max
    (((Metric.continuous_infDist_pt _).div_const s).sub continuous_const))

theorem cut_nonneg (s : ℝ) (y : ℂ) : 0 ≤ cut U s y := le_min zero_le_one (le_max_left _ _)

theorem cut_le (s : ℝ) (y : ℂ) : cut U s y ≤ 1 := min_le_left _ _

theorem cut_one {s : ℝ} (hs : 0 < s) {y : ℂ} (h : 3 * s ≤ infDist y (points U)ᶜ) : cut U s y = 1 := by
  have h1 : 3 ≤ infDist y (points U)ᶜ / s := by rwa [le_div_iff₀ hs]
  rw [cut, max_eq_right (by linarith), min_eq_left (by linarith)]

theorem cut_ne {s : ℝ} (hs : 0 < s) {y : ℂ} (h : cut U s y ≠ 0) : 2 * s < infDist y (points U)ᶜ := by
  by_contra h0
  push Not at h0
  have h1 : infDist y (points U)ᶜ / s ≤ 2 := by rwa [div_le_iff₀ hs]
  exact h (by rw [cut, max_eq_left (by linarith), min_eq_right zero_le_one])

theorem mem_of_infDist {y : ℂ} (h : 0 < infDist y (points U)ᶜ) : y ∈ points U := by
  by_contra h0
  rw [Metric.infDist_zero_of_mem h0] at h
  exact lt_irrefl _ h

theorem cut_mem {s : ℝ} (hs : 0 < s) {y : ℂ} (h : cut U s y ≠ 0) : y ∈ points U :=
  mem_of_infDist ((by positivity : (0 : ℝ) < 2 * s).trans (cut_ne hs h))

/-- the supports -/
def KU (hU : Bornology.IsBounded (points U)) {s : ℝ} (hs : 0 < s) : Compacts ℂ :=
  ⟨{x | s ≤ infDist x (points U)ᶜ}, Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
    (hU.subset fun _ hx => mem_of_infDist (hs.trans_le hx))⟩

theorem KU_sub (hU : Bornology.IsBounded (points U)) {s : ℝ} (hs : 0 < s) :
    (KU hU hs : Set ℂ) ⊆ U := fun _ hx => mem_of_infDist (U := U) (hs.trans_le hx)

theorem fam_contDiff (U : Window) (s : ℝ) (y : ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => cut U s y * mol s (x - y) :=
  contDiff_const.mul ((mol_contDiff s).comp (contDiff_id.sub contDiff_const))

theorem fam_zero (hU : Bornology.IsBounded (points U)) {s : ℝ} (hs : 0 < s) (y : ℂ) :
    ∀ x ∉ (KU hU hs : Set ℂ), cut U s y * mol s (x - y) = 0 := fun x hx => by
  by_cases h : cut U s y = 0
  · rw [h, zero_mul]
  · rw [mol_zero hs, mul_zero]
    by_contra h1
    push Not at h1
    refine hx (?_ : s ≤ infDist x (points U)ᶜ)
    have h2 := Metric.infDist_le_infDist_add_dist (s := (points U)ᶜ) (x := y) (y := x)
    rw [dist_comm, dist_eq_norm] at h2
    linarith [cut_ne hs h]

/-- `mol s (· - y)`, cut off near the boundary of `U`, as a test -/
def sm (hU : Bornology.IsBounded (points U)) {s : ℝ} (hs : 0 < s) (y : ℂ) : Test U :=
  TestFunction.ofSupportedInCLM ℝ (KU_sub hU hs)
    (testFamK (KU hU hs) (fun y x => cut U s y * mol s (x - y)) (fam_contDiff U s) (fam_zero hU hs) y)

theorem sm_apply (hU : Bornology.IsBounded (points U)) {s : ℝ} (hs : 0 < s) (y x : ℂ) :
    sm hU hs y x = cut U s y * mol s (x - y) := rfl

theorem sm_cont (hU : Bornology.IsBounded (points U)) {s : ℝ} (hs : 0 < s) : Continuous (sm hU hs) := by
  have hD : ∀ i : ℕ, Continuous fun p : ℂ × ℂ =>
      iteratedFDeriv ℝ i (fun x => cut U s p.1 * mol s (x - p.1)) p.2 := by
    intro i
    have e : (fun p : ℂ × ℂ => iteratedFDeriv ℝ i (fun x => cut U s p.1 * mol s (x - p.1)) p.2)
        = fun p => cut U s p.1 • iteratedFDeriv ℝ i (mol s) (p.2 - p.1) := by
      funext p
      have h1 : (fun x => cut U s p.1 * mol s (x - p.1)) =
        fun x => cut U s p.1 • (fun x => mol s (x - p.1)) x := rfl
      rw [h1, iteratedFDeriv_const_smul_apply' (f := fun x => mol s (x - p.1))
        (((mol_contDiff s).comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le
          (by exact_mod_cast le_top)), iteratedFDeriv_comp_sub]
    rw [e]
    exact ((cut_cont s).comp continuous_fst).smul
      (((mol_contDiff s).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        (continuous_snd.sub continuous_fst))
  exact (TestFunction.ofSupportedInCLM ℝ (KU_sub hU hs)).continuous.comp
    (continuous_testFamK _ _ (fam_contDiff U s) (fam_zero hU hs) hD)

theorem sm_zero (hU : Bornology.IsBounded (points U)) {s : ℝ} (hs : 0 < s) {y : ℂ} (h : y ∉ points U) :
    sm hU hs y = 0 := TestFunction.ext fun x => by
  rw [sm_apply, not_not.1 fun h' => h (cut_mem hs h'), zero_mul]; rfl

theorem sm_meas (hU : Bornology.IsBounded (points U)) {s : ℝ} (hs : 0 < s) :
    Measurable fun p : Fld U × ℂ => p.1 (sm hU hs p.2) := by
  have := measurable_uncurry_of_continuous_of_measurable (u := fun (y : ℂ) (T : Fld U) => T (sm hU hs y))
    (fun T => (map_continuous T).comp (sm_cont hU hs)) (fun y => measurable_distOn_apply _)
  exact this.comp measurable_swap

/-! ## Convolution -/

/-- `ψ * mol s` -/
def cv (ψ : ℂ → ℝ) (s : ℝ) : ℂ → ℝ := ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mol s

theorem cv_apply (ψ : ℂ → ℝ) (s : ℝ) (x : ℂ) : cv ψ s x = ∫ y, ψ y * mol s (x - y) := rfl

theorem cv_cont {ψ : ℂ → ℝ} (hψ : Continuous ψ) {s : ℝ} (hs : 0 < s) : Continuous (cv ψ s) :=
  (mol_supp hs).continuous_convolution_right _ hψ.locallyIntegrable (mol_cont s)

theorem cv_comm {ψ : ℂ → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) : cv (cv ψ s) t = cv (cv ψ t) s := by
  have key : ∀ {s t : ℝ}, 0 < s → 0 < t → cv (cv ψ s) t =
      ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (mol s ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mol t) := by
    intro s t hs ht
    funext x
    refine convolution_assoc _ _ _ _ (fun a b c => mul_assoc a b c) hψ.aestronglyMeasurable
      (mol_cont s).aestronglyMeasurable (mol_cont t).aestronglyMeasurable
      (Eventually.of_forall ((mol_supp hs).convolutionExists_right _ hψ.locallyIntegrable (mol_cont s)))
      (Eventually.of_forall ((mol_supp ht).norm.convolutionExists_right _
        (mol_cont s).norm.locallyIntegrable (mol_cont t).norm)) ?_
    exact hc.norm.convolutionExists_left_of_continuous_right _ hψ.norm.locallyIntegrable
      ((mol_supp ht).norm.continuous_convolution_right _ (mol_cont s).norm.locallyIntegrable
        (mol_cont t).norm) x
  rw [key hs ht, key ht hs]
  congr 1
  rw [← convolution_flip]
  congr 1
  ext; simp

/-- **Smoothing under the pairing**: `T (φ * mol s) = ∫ φ(y) T(mol s (· - y)) dy`. -/
theorem pair_cv (hU : Bornology.IsBounded (points U)) (T : Fld U) {φ : ℂ → ℝ} (hφ : Continuous φ)
    {K : Compacts ℂ} (hKU : (K : Set ℂ) ⊆ U) {R : ℝ} (hR : ∀ y, R < ‖y‖ → φ y = 0) {s : ℝ} (hs : 0 < s)
    (hK : ∀ y x, φ y ≠ 0 → ‖x - y‖ ≤ s → x ∈ (K : Set ℂ)) (h1 : ∀ y, φ y ≠ 0 → cut U s y = 1) :
    ∃ I : Test U, (∀ x, I x = cv φ s x) ∧ T I = ∫ y, φ y * T (sm hU hs y) := by
  obtain ⟨F, hF, I, hI, hL⟩ := exists_conv_pairing_on (K' := K) (mol_contDiff s) (S := s)
    (fun x hx => mol_zero hs hx) hR hφ fun y x h => hK y x (left_ne_zero_of_mul h)
      (not_lt.1 fun h' => right_ne_zero_of_mul h (mol_zero hs h'))
  refine ⟨TestFunction.ofSupportedInCLM ℝ hKU I, hI, ?_⟩
  refine (hL (T.comp (TestFunction.ofSupportedInCLM ℝ hKU))).trans (integral_congr_ae
    (Eventually.of_forall fun y => ?_))
  change T (TestFunction.ofSupportedInCLM ℝ hKU (F y)) = φ y * T (sm hU hs y)
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  refine TestFunction.ext fun x => ?_
  change F y x = φ y * (cut U s y * mol s (x - y))
  rw [hF]
  by_cases h : φ y = 0
  · rw [h, zero_mul, zero_mul]
  · rw [h1 y h, one_mul]

end MoT.S03A3
