import IGBlueprint.Lib.N72_7FinCcfTrn
import IGBlueprint.Lib.N72_7FinCcpDefs
import IGBlueprint.Lib.N72_7FinAbtTur
import IGBlueprint.Lib.N72_7FinAbtWay

/-!
# Node 72.7, `CcpField`: the passage field in the chart of the corner

`mo z = z / (16 - 2 z)`, `phc A ρ = ph A ρ ∘ mo`: the half-plane as a half disc about the point `A` of the circle. `twc`: the argument of the derivative of `phc`.
`ac`: the argument of the chart `corF`, with no choice in it. `field_cor`: the passage field on the whole half-plane, from the field in the domain at the time `v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ccf

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_5Fin (mE passageField)
open IGBlueprint.Lib.N72_0Fin.Ltc (Us norm_inv pts_Us dom_sub)
open IGBlueprint.Lib.N72_6Fin (up_sub)
open IGBlueprint.Lib.N72_6Fin.Car (padd passage_eq padd_cont proj_val)
open IGBlueprint.Lib.N47_2FinLaw (ar0 ar0_eq_arg ar0_argOf ar0_cont ar0_pos argMul argDiv)
open IGBlueprint.Lib.N72_7Fin.Abf
open IGBlueprint.Lib.N72_7Fin.Abt (yy yy_H yy_cont yy_up th cov cov_log ar_F_cont mu_H ne_of_H exp_D arg_ninv)
open QuantumZipper (Hbar)

/-! ### The coordinate -/

def mo (z : ℂ) : ℂ := z / (16 - 2 * z)

/-- The argument of its derivative. -/
def am (z : ℂ) : ℝ := -(2 * (16 - 2 * z).arg)

theorem mo_im (z : ℂ) : (mo z).im = 16 * z.im / Complex.normSq (16 - 2 * z) := by
  unfold mo
  rw [Complex.div_im]
  have a1 : (16 - 2 * z).re = 16 - 2 * z.re := by simp
  have a2 : (16 - 2 * z).im = -(2 * z.im) := by simp
  rw [a1, a2]; ring

theorem den_ne {z : ℂ} (h : z ≠ 8) : 16 - 2 * z ≠ 0 := fun e => h (by linear_combination (-1 / 2 : ℂ) * e)

theorem ne_eight {z : ℂ} (hz : z ∈ H) : z ≠ 8 := fun e => by
  have h : 0 < z.im := hz
  rw [e, show (8 : ℂ) = ((8 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im] at h; exact lt_irrefl _ h

theorem mo_up {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (mo z).im := by
  rw [mo_im]; exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

theorem mo_H {z : ℂ} (hz : z ∈ H) : mo z ∈ H := by
  show 0 < (mo z).im
  rw [mo_im]; exact div_pos (mul_pos (by norm_num) hz) (Complex.normSq_pos.2 (den_ne (ne_eight hz)))

theorem mo_deriv {z : ℂ} (h : z ≠ 8) : HasDerivAt mo (((16 : ℝ) : ℂ) / ((16 - 2 * z) * (16 - 2 * z))) z := by
  have h1 := den_ne h
  have h2 : HasDerivAt (fun z : ℂ => 16 - 2 * z) (-(2 * 1)) z := ((hasDerivAt_id z).const_mul (2 : ℂ)).const_sub 16
  refine ((hasDerivAt_id z).div h2 h1).congr_deriv ?_
  simp only [id]; push_cast; field_simp; ring

theorem mo_inj : InjOn mo H := fun z hz w hw e => by
  have h1 := den_ne (ne_eight hz)
  have h2 := den_ne (ne_eight hw)
  unfold mo at e
  rw [div_eq_div_iff h1 h2] at e
  linear_combination e / 16

theorem mo_small {z : ℂ} {R : ℝ} (h : ‖z‖ < R) (hR : R < 8) : ‖mo z‖ < R / (16 - 2 * R) := by
  have h1 : 16 - 2 * R < ‖16 - 2 * z‖ := by
    have := norm_sub_norm_le (16 : ℂ) (2 * z)
    rw [norm_mul] at this; norm_num at this; linarith
  have h2 : 0 < 16 - 2 * R := by linarith
  unfold mo
  rw [norm_div, div_lt_div_iff₀ (h2.trans h1) h2]
  have h3 := norm_nonneg z
  nlinarith

theorem mo_real (y : ℝ) : mo y = ((y / (16 - 2 * y) : ℝ) : ℂ) := by unfold mo; push_cast; rfl

theorem mo_neg {y : ℝ} (h : y < 0) : y / (16 - 2 * y) ∈ Ioo (-(1 / 2) : ℝ) 0 := by
  have h1 : 0 < 16 - 2 * y := by linarith
  exact ⟨by rw [lt_div_iff₀ h1]; linarith, div_neg_of_neg_of_pos h h1⟩

theorem hdc_eq {z : ℂ} (h : z ≠ 8) : hdc (pt z) = mu (mo z) := by
  have hn := den_ne h
  unfold hdc mu
  congr 1
  by_cases h0 : z = 0
  · subst h0
    rw [N33_1Fin.exchange_zero, show translate 2 (dilation 16 pole) = pole from rfl, N33_1Fin.exchange_pole]
    unfold mo; rw [zero_div]
  · rw [N33_1Fin.exchange_pt h0, show translate 2 (dilation 16 (pt (-z⁻¹))) = pt (((16 : ℝ) : ℂ) * -z⁻¹ + 2) from rfl]
    have h1 : ((16 : ℝ) : ℂ) * -z⁻¹ + 2 = -((16 - 2 * z) / z) := by push_cast; field_simp; ring
    rw [h1, N33_1Fin.exchange_pt (neg_ne_zero.2 (div_ne_zero hn h0))]
    unfold mo; congr 1; rw [inv_neg, neg_neg, inv_div]

/-! ### The chart -/

variable {W : Angle} {v : ℝ≥0} {p : ConeProfile} {x : DiskPair} {A ρ : ℝ}

/-- The coordinate in the half-plane of the angles. -/
def xi (A ρ : ℝ) (z : ℂ) : ℂ := yy A ρ (mo z)

/-- The chart of the disc. -/
def phc (A ρ : ℝ) (z : ℂ) : ℂ := ph A ρ (mo z)

/-- The argument of its derivative. -/
def twc (A ρ : ℝ) (z : ℂ) : ℝ := ta A ρ (mo z) + am z

/-- The argument of the derivative of `xi`. -/
def bc (A ρ : ℝ) (z : ℂ) : ℝ := twc A ρ z - (π / 2 + (xi A ρ z).re)

/-- **The calibrated argument** of the chart. -/
def ac (W : Angle) (v : ℝ≥0) (A ρ : ℝ) (z : ℂ) : ℝ := th W v (xi A ρ z) - 2 * ar0 (radialCoverInv W v (xi A ρ z)) + bc A ρ z

/-- The added function. -/
def adc (p : ConeProfile) (A ρ : ℝ) (z : ℂ) : ℝ := period (dual p.K) / 2 + 2 * π * chi (dual p.K) - p.circular.strength p.K * (xi A ρ z).re -
  p.b * (xi A ρ z).im - chi (dual p.K) * twc A ρ z

theorem phc_exp (z : ℂ) : phc A ρ z = Complex.exp (Complex.I * xi A ρ z) := rfl

theorem mo_diff : DifferentiableOn ℂ mo H := fun _ hz => (mo_deriv (ne_eight hz)).differentiableAt.differentiableWithinAt

theorem xi_H (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ H) : xi A ρ z ∈ H := yy_H hρ (mo_H hz)

theorem phc_D (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ H) : phc A ρ z ∈ D := exp_D (xi_H hρ hz)

theorem phc_diff : DifferentiableOn ℂ (phc A ρ) H := ph_diff.comp mo_diff fun _ hz => mo_H hz

theorem phc_inj (hρ : 0 < ρ) (hπ : ρ ≤ π) : InjOn (phc A ρ) H := (ph_inj hρ hπ).comp mo_inj fun _ hz => mo_H hz

theorem mo_cont : ContinuousOn mo {8}ᶜ := fun _ hz => (mo_deriv hz).continuousAt.continuousWithinAt

theorem xi_cont : ContinuousOn (xi A ρ) ({z | 0 ≤ z.im} ∩ {8}ᶜ) := yy_cont.comp (mo_cont.mono inter_subset_right) fun _ hz => mo_up hz.1

theorem up_ne : H ⊆ {z : ℂ | 0 ≤ z.im} ∩ {8}ᶜ := fun _ hz => ⟨up_sub hz, ne_eight hz⟩

theorem am_at {z : ℂ} (h : 16 - 2 * z ∈ Complex.slitPlane) : ContinuousAt am z := by
  have h1 : ContinuousAt (fun z : ℂ => 16 - 2 * z) z := by fun_prop
  exact (continuousAt_const.mul (ContinuousAt.comp (g := Complex.arg) (f := fun z : ℂ => 16 - 2 * z) (Complex.continuousAt_arg h) h1)).neg

theorem am_slit {z : ℂ} (hz : z ∈ H) : 16 - 2 * z ∈ Complex.slitPlane := Or.inr (by
  have h : 0 < z.im := hz
  have : (16 - 2 * z).im = -(2 * z.im) := by simp
  rw [this]; linarith)

theorem am_argOf {z : ℂ} (h : z ≠ 8) : ArgOf (am z) (deriv mo z) := by
  rw [(mo_deriv h).deriv]
  have h1 := N27_1Fin.argOf_arg (den_ne h)
  have h2 := argDiv (N27_1Fin.argOf_arg (Complex.ofReal_ne_zero.2 (show (16 : ℝ) ≠ 0 by norm_num))) (argMul h1 h1)
  rw [Complex.arg_ofReal_of_nonneg (by norm_num)] at h2
  convert h2 using 1
  unfold am; ring

/-- `twc` is the argument of the derivative of `phc`. -/
theorem twc_lift (hρ : 0 < ρ) : Lift H (phc A ρ) (twc A ρ) := by
  refine ⟨((ta_lift hρ).1.comp mo_diff.continuousOn fun _ hz => mo_H hz).add fun z hz => (am_at (am_slit hz)).continuousWithinAt, fun z hz => ?_⟩
  have h1 := (mo_deriv (ne_eight hz)).differentiableAt
  have h2 := (ph_deriv (y := A) (ρ := ρ) (mo_H hz)).differentiableAt
  have h3 : deriv (phc A ρ) z = deriv (ph A ρ) (mo z) * deriv mo z := (h2.hasDerivAt.comp z h1.hasDerivAt).deriv
  rw [h3]
  exact argMul ((ta_lift hρ).2 _ (mo_H hz)) (am_argOf (ne_eight hz))

theorem xi_deriv (z : ℂ) (hz : z ∈ H) : HasDerivAt (xi A ρ) (ρ * ((1 + mu (mo z) ^ 2) ^ 2 / (1 - mu (mo z) ^ 2)) * deriv mo z) z :=
  HasDerivAt.comp z (((mu_deriv (mo_H hz)).const_mul (ρ : ℂ)).const_add (A : ℂ)) (mo_deriv (ne_eight hz)).differentiableAt.hasDerivAt

theorem bc_lift (hρ : 0 < ρ) : Lift H (xi A ρ) (bc A ρ) := by
  have h1 := twc_lift (A := A) hρ
  refine ⟨h1.1.sub (continuousOn_const.add (Complex.continuous_re.comp_continuousOn (xi_cont.mono up_ne))), fun z hz => ?_⟩
  have h2 := xi_deriv (A := A) (ρ := ρ) z hz
  have h3 : deriv (phc A ρ) z = Complex.exp (Complex.I * xi A ρ z) * (Complex.I * deriv (xi A ρ) z) := by
    rw [h2.deriv]; exact ((h2.const_mul Complex.I).cexp).deriv
  have h4 := h1.2 z hz
  have h5 : ArgOf (π / 2 + (xi A ρ z).re) (Complex.exp (Complex.I * xi A ρ z) * Complex.I) := by
    have e1 := N49_1Fin.argOf_exp (Complex.I * xi A ρ z)
    have e2 := argMul e1 (N27_1Fin.argOf_arg Complex.I_ne_zero)
    rw [Complex.arg_I] at e2
    convert e2 using 1
    simp; ring
  have h6 := argDiv h4 h5
  have e : deriv (phc A ρ) z / (Complex.exp (Complex.I * xi A ρ z) * Complex.I) = deriv (xi A ρ) z := by
    rw [h3]
    have := Complex.exp_ne_zero (Complex.I * xi A ρ z)
    have := Complex.I_ne_zero
    field_simp
  rwa [e] at h6

/-! ### The turns -/

theorem corF_pt (hρ : 0 < ρ) (hA : AllGen x.1.W) {z : ℂ} (hz : z ∈ H) : radialCoverInv x.1.W v (xi (corA p x v) ρ z) ∈ H ∧
    corF p x v ρ (pt z) = pt (-(radialCoverInv x.1.W v (xi (corA p x v) ρ z))⁻¹) := by
  have h1 : radialCoverInv x.1.W v (xi (corA p x v) ρ z) ∈ H := (cov hA).plate.up (xi_H hρ hz)
  refine ⟨h1, ?_⟩
  unfold corF
  rw [hdc_eq (ne_eight hz)]
  exact Abt.dn_pt (ne_of_H h1)

/-- The coordinate `mu` keeps the sign of a real point. -/
theorem mu_sign {t : ℝ} (h : |t| < 1 / 2) : mu t = (((mu t).re : ℝ) : ℂ) ∧ (t < 0 → (mu t).re < 0) ∧ (0 < t → 0 < (mu t).re) := by
  obtain ⟨h1, h2⟩ := mu_real h
  have e : mu t = (((mu t).re : ℝ) : ℂ) := Complex.ext rfl (by simp [h1])
  obtain ⟨h3, h4⟩ := mu_sE (z := (t : ℂ)) (by simp)
  rw [N72_5Fin.sE_eq, div_eq_iff h4] at h3
  set m := (mu t).re
  rw [e] at h3
  have h5 : m = t * (1 + m ^ 2) := by exact_mod_cast h3
  have h6 : 0 < 1 + m ^ 2 := by positivity
  exact ⟨e, fun ht => by rw [h5]; exact mul_neg_of_neg_of_pos ht h6, fun ht => by rw [h5]; exact mul_pos ht h6⟩

/-- The real points of the coordinate. -/
theorem xi_real {t : ℝ} (h : |t / (16 - 2 * t)| < 1 / 2) : xi A ρ t = ((A + ρ * (mu (mo t)).re : ℝ) : ℂ) ∧ |(mu (mo t)).re| < 1 := by
  rw [mo_real]
  obtain ⟨h1, -⟩ := mu_sign h
  refine ⟨?_, (mu_real h).2⟩
  unfold xi yy
  rw [mo_real, h1]; push_cast; simp

theorem xi_neg (hρ : 0 < ρ) {y : ℝ} (hy : y < 0) : ∃ θ ∈ Ioo (A - ρ) A, xi A ρ y = (θ : ℂ) := by
  have h0 := mo_neg hy
  have h1 : |y / (16 - 2 * y)| < 1 / 2 := abs_lt.2 ⟨h0.1, by linarith [h0.2]⟩
  obtain ⟨h2, h3⟩ := xi_real (A := A) (ρ := ρ) h1
  have h4 := (mu_sign h1).2.1 h0.2
  rw [← mo_real] at h4
  have h5 := abs_lt.1 h3
  exact ⟨_, ⟨by nlinarith, by nlinarith⟩, h2⟩

end IGBlueprint.Lib.N72_7Fin.Ccf
