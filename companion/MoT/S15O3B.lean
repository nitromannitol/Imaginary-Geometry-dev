import IGBlueprint.Lib.N9_5FinSob
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import Mathlib

/-!
# 15.O3, part B: the Gagliardo norm and the norm of Fourier are equivalent

The library has `‖f‖²_{H^ε} ≤ ‖f‖² + c [f]²`. Here is the other direction, `‖f‖² + [f]² ≤ C ‖f‖²_{H^ε}`, and both for
`IGBlueprint.sobolevSq`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff FourierTransform RealInnerProductSpace

namespace MoT.S15O3

open InteractingSLE.Sobolev (gagSq l2Sq gagMult gagJ gagG gagKer sobWeight gagConst cplx)

theorem char_sub_le (z ξ : ℂ) : ‖((𝐞 ⟪z, ξ⟫ : Circle) : ℂ) - 1‖ ^ 2 ≤ 4 * min 1 ((π * ‖ξ‖) ^ 2 * ‖z‖ ^ 2) := by
  rw [Real.fourierChar_apply, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  set t : ℝ := ⟪z, ξ⟫
  have ht : |t| ≤ ‖z‖ * ‖ξ‖ := abs_real_inner_le_norm z ξ
  rw [show 2 * π * t / 2 = π * t by ring, sq_abs, mul_pow]
  rcases le_total 1 ((π * ‖ξ‖) ^ 2 * ‖z‖ ^ 2) with h | h
  · rw [min_eq_left h]
    nlinarith [Real.sin_sq_le_one (π * t)]
  · rw [min_eq_right h]
    have h1 : Real.sin (π * t) ^ 2 ≤ (π * t) ^ 2 := sq_le_sq.2 Real.abs_sin_le_abs
    have h2 : t ^ 2 ≤ (‖z‖ * ‖ξ‖) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have h3 : (π * t) ^ 2 ≤ π ^ 2 * (‖z‖ * ‖ξ‖) ^ 2 := by rw [mul_pow]; gcongr
    calc 2 ^ 2 * Real.sin (π * t) ^ 2 ≤ 4 * (π ^ 2 * (‖z‖ * ‖ξ‖) ^ 2) := by linarith
      _ = _ := by ring

/-- The multiplier of the Gagliardo seminorm is at most `C (1 + |ξ|²)^ε`. -/
theorem mult_le {ε : ℝ} (hε : 0 < ε) (ξ : ℂ) : gagMult ε ξ ≤ 4 * gagJ ε π * ENNReal.ofReal (sobWeight ε ξ) := by
  have h1 : gagMult ε ξ ≤ 4 * gagJ ε (π * ‖ξ‖) := by
    unfold gagMult gagJ
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left (char_sub_le z ξ) (InteractingSLE.Sobolev.gagKer_nonneg ε z)
    unfold gagG; linarith
  refine h1.trans ?_
  rw [mul_assoc]
  gcongr
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have : gagJ ε (π * ‖(0 : ℂ)‖) = 0 := by unfold gagJ gagG; simp
    rw [this]; exact zero_le
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have h2 := InteractingSLE.Sobolev.gagJ_div (ε := ε) π (inv_pos.2 hn)
  rw [div_inv_eq_mul] at h2
  rw [h2, mul_comm]
  gcongr
  rw [Real.inv_rpow hn.le, ← Real.rpow_neg hn.le, neg_neg, Real.rpow_mul hn.le, Real.rpow_two]
  exact Real.rpow_le_rpow (by positivity) (by linarith) hε.le

theorem gag_le {ε : ℝ} (hε : 0 < ε) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    gagSq ε f ≤ 4 * gagJ ε π * InteractingSLE.Sobolev.sobolevSq ε f := by
  rw [InteractingSLE.Sobolev.gagSq_eq_lintegral_fourier hf hfc]
  unfold InteractingSLE.Sobolev.sobolevSq
  have hm : Measurable fun ξ => ENNReal.ofReal (‖𝓕 (cplx f) ξ‖ ^ 2 * sobWeight ε ξ) :=
    (((InteractingSLE.Sobolev.continuous_fourier_cplx hf hfc).norm.pow 2).mul
      (InteractingSLE.Sobolev.continuous_sobWeight ε)).measurable.ennreal_ofReal
  rw [← lintegral_const_mul _ hm]
  refine lintegral_mono fun ξ => ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  calc _ ≤ ENNReal.ofReal (‖𝓕 (cplx f) ξ‖ ^ 2) * (4 * gagJ ε π * ENNReal.ofReal (sobWeight ε ξ)) := by gcongr; exact mult_le hε ξ
    _ = _ := by ring

theorem l2_le_sob {ε : ℝ} (hε : 0 ≤ ε) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    l2Sq f ≤ InteractingSLE.Sobolev.sobolevSq ε f := by
  rw [← InteractingSLE.Sobolev.lintegral_sq_fourier_eq_l2Sq hf hfc]
  refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
  exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow (by nlinarith [norm_nonneg ξ]) hε)

/-- The norm of Gagliardo. -/
def gag (ε : ℝ) (f : ℂ → ℝ) : ℝ≥0∞ := l2Sq f + gagSq ε f

/-- `‖f‖² + [f]² ≤ C ‖f‖²_{H^ε}`. -/
theorem gag_le_sob {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ C : ℝ≥0, ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    gag ε f ≤ ENNReal.ofReal (C * IGBlueprint.sobolevSq ε f) := by
  have hJ : 1 + 4 * gagJ ε π ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (by simp) (InteractingSLE.Sobolev.gagJ_lt_top hε hε1 _).ne⟩
  refine ⟨(1 + 4 * gagJ ε π).toNNReal, fun f hf hfc => ?_⟩
  have h1 := Lib.N4_7Reg.sobolevSq_le_sobIG hf hfc hε.le
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * π) ^ 2) := by
    rw [ENNReal.one_le_ofReal]; nlinarith [Real.pi_gt_three]
  have h3 : InteractingSLE.Sobolev.sobolevSq ε f ≤ ENNReal.ofReal (IGBlueprint.sobolevSq ε f) := (le_mul_of_one_le_left zero_le h2).trans h1
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hJ]
  calc gag ε f ≤ InteractingSLE.Sobolev.sobolevSq ε f + 4 * gagJ ε π * InteractingSLE.Sobolev.sobolevSq ε f :=
        add_le_add (l2_le_sob hε.le hf hfc) (gag_le hε hf hfc)
    _ = (1 + 4 * gagJ ε π) * InteractingSLE.Sobolev.sobolevSq ε f := by ring
    _ ≤ _ := by gcongr

/-- `‖f‖²_{H^ε} ≤ C (‖f‖² + [f]²)`. -/
theorem sob_le_gag {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ C : ℝ≥0, ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ENNReal.ofReal (IGBlueprint.sobolevSq ε f) ≤ C * gag ε f := by
  have hc : ENNReal.ofReal (gagConst ε) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact InteractingSLE.Sobolev.gagConst_pos ε
  set A : ℝ≥0∞ := ENNReal.ofReal ((2 * π) ^ 2 * (4 * π ^ 2) ^ ε)
  set B : ℝ≥0∞ := 1 + (ENNReal.ofReal (gagConst ε))⁻¹
  have hB : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨by simp, ENNReal.inv_ne_top.2 hc⟩
  refine ⟨(A * B).toNNReal, fun f hf hfc => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB), mul_assoc]
  refine (Lib.N4_7.sobIG_le hf hfc hε.le).trans ?_
  gcongr
  refine (InteractingSLE.Sobolev.sobolevSq_le_l2Sq_add_gagSq hf hfc hε hε1.le).trans ?_
  unfold gag
  calc l2Sq f + (ENNReal.ofReal (gagConst ε))⁻¹ * gagSq ε f
      ≤ l2Sq f + (ENNReal.ofReal (gagConst ε))⁻¹ * gagSq ε f + (gagSq ε f + (ENNReal.ofReal (gagConst ε))⁻¹ * l2Sq f) := le_self_add
    _ = _ := by simp only [B]; ring

end MoT.S15O3
