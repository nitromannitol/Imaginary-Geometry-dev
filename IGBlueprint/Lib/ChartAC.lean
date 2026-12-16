import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # Absolutely continuous paths: small tools

* `ac_exp_comp`, `ac_inv_comp`, `ac_cot_comp`: closure of absolute continuity;
* `eq_mul_exp_of_ae_deriv`: an absolutely continuous `F` with `F' = F φ` almost everywhere is
  `F 0 · exp(∫ φ)`;
* `eq_of_ae_deriv`: an absolutely continuous `F` with `F' = f` almost everywhere (for an
  integrable `f`) is `F 0 + ∫ f`. -/

namespace IGBlueprint.Lib.ChartAC

theorem lipschitzOnWith_exp (M : ℝ) :
    LipschitzOnWith (Real.exp M).toNNReal Real.exp (Iic M) := by
  refine (convex_Iic M).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) fun x hx => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (Real.exp_pos _).le, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos x)]
  exact Real.exp_le_exp.2 hx

theorem ac_exp_comp {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (f x)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  exact (lipschitzOnWith_exp C).comp_absolutelyContinuousOnInterval
    (fun x hx => (le_abs_self _).trans (by simpa using hC x hx)) hf

theorem lipschitzOnWith_inv {m : ℝ} (hm : 0 < m) :
    LipschitzOnWith (1 / m ^ 2).toNNReal (fun x : ℝ => x⁻¹) {x | m ≤ |x|} := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx; linarith
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy; linarith
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq,
    inv_sub_inv hx0 hy0, abs_div, abs_mul]
  have hxy : m ^ 2 ≤ |x| * |y| := by
    rw [sq]; exact mul_le_mul hx hy hm.le (abs_nonneg _)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < |x| * |y|), abs_sub_comm]
  calc |x - y| = 1 / m ^ 2 * |x - y| * m ^ 2 := by field_simp
    _ ≤ 1 / m ^ 2 * |x - y| * (|x| * |y|) := by gcongr

theorem ac_inv_comp {f : ℝ → ℝ} {a b m : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hm : 0 < m) (hfm : ∀ x ∈ uIcc a b, m ≤ |f x|) :
    AbsolutelyContinuousOnInterval (fun x => (f x)⁻¹) a b :=
  (lipschitzOnWith_inv hm).comp_absolutelyContinuousOnInterval (fun x hx => hfm x hx) hf

theorem ac_cot_comp {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hs : ∀ x ∈ uIcc a b, Real.sin (f x) ≠ 0) :
    AbsolutelyContinuousOnInterval (fun x => Real.cot (f x)) a b := by
  have hsc : ContinuousOn (fun x => |Real.sin (f x)|) (uIcc a b) :=
    (Real.continuous_sin.comp_continuousOn hf.continuousOn).abs
  obtain ⟨x0, hx0, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc hsc
  have hm : 0 < |Real.sin (f x0)| := abs_pos.2 (hs x0 hx0)
  have hsin : AbsolutelyContinuousOnInterval (fun x => Real.sin (f x)) a b :=
    Real.lipschitzWith_sin.comp_absolutelyContinuousOnInterval hf
  have hcos : AbsolutelyContinuousOnInterval (fun x => Real.cos (f x)) a b :=
    Real.lipschitzWith_cos.comp_absolutelyContinuousOnInterval hf
  have hinv := ac_inv_comp hsin hm fun x hx => hmin hx
  have e : (fun x => Real.cot (f x)) = fun x => Real.cos (f x) * (Real.sin (f x))⁻¹ := by
    funext x; rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
  rw [e]
  exact hcos.fun_mul hinv

theorem ac_integral {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T)
    (c : ℝ) : AbsolutelyContinuousOnInterval (fun x => c + ∫ v in (0 : ℝ)..x, f v) 0 T := by
  have h := hf.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 T :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  exact hc.fun_add h

theorem ae_mem_Ioo {T : ℝ} (hT : 0 ≤ T) {p : ℝ → Prop} (h : ∀ᵐ r, r ∈ Ioo 0 T → p r) :
    ∀ᵐ r, r ∈ uIcc 0 T → p r := by
  filter_upwards [h, Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume T] with r hr h0 hT'
  intro hmem
  rw [uIcc_of_le hT] at hmem
  exact hr ⟨lt_of_le_of_ne hmem.1 h0.symm, lt_of_le_of_ne hmem.2 hT'⟩

/-- **A linear equation for absolutely continuous functions.** -/
theorem eq_mul_exp_of_ae_deriv {F φ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hF : AbsolutelyContinuousOnInterval F 0 T) (hφ : IntervalIntegrable φ volume 0 T)
    (hd : ∀ᵐ r, r ∈ Ioo 0 T → HasDerivAt F (F r * φ r) r ∧
      HasDerivAt (fun x => ∫ v in (0 : ℝ)..x, φ v) (φ r) r) :
    ∀ r ∈ Icc 0 T, F r = F 0 * Real.exp (∫ v in (0 : ℝ)..r, φ v) := by
  have hΦ := ac_integral hT hφ 0
  simp only [zero_add] at hΦ
  have hE := ac_exp_comp hΦ.fun_neg
  have hH := hF.fun_mul hE
  have h0 : ∀ᵐ x, x ∈ uIcc 0 T →
      HasDerivAt (fun x => F x * Real.exp (-∫ v in (0 : ℝ)..x, φ v)) 0 x := by
    refine ae_mem_Ioo hT (hd.mono fun x hx hmem => ?_)
    obtain ⟨h1, h2⟩ := hx hmem
    exact (h1.mul (h2.neg.exp)).congr_deriv (by ring)
  obtain ⟨C0, hC⟩ := hH.const_of_ae_hasDerivAt_zero h0
  intro r hr
  have hr' : r ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact hr
  have h1 := hC r hr'
  have h2 := hC 0 left_mem_uIcc
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at h2
  rw [← h2] at h1
  have hpos := Real.exp_pos (∫ v in (0 : ℝ)..r, φ v)
  calc F r = F r * Real.exp (-∫ v in (0 : ℝ)..r, φ v) * Real.exp (∫ v in (0 : ℝ)..r, φ v) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = F 0 * Real.exp (∫ v in (0 : ℝ)..r, φ v) := by rw [h1]

/-- **FTC for absolutely continuous functions with an a.e. derivative.** -/
theorem eq_of_ae_deriv {F f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hF : AbsolutelyContinuousOnInterval F 0 T) (hf : IntervalIntegrable f volume 0 T)
    (hd : ∀ᵐ r, r ∈ Ioo 0 T → HasDerivAt F (f r) r ∧
      HasDerivAt (fun x => ∫ v in (0 : ℝ)..x, f v) (f r) r) :
    ∀ r ∈ Icc 0 T, F r = F 0 + ∫ v in (0 : ℝ)..r, f v := by
  have hI := ac_integral hT hf 0
  simp only [zero_add] at hI
  have hH := hF.fun_sub hI
  have h0 : ∀ᵐ x, x ∈ uIcc 0 T →
      HasDerivAt (fun x => F x - ∫ v in (0 : ℝ)..x, f v) 0 x := by
    refine ae_mem_Ioo hT (hd.mono fun x hx hmem => ?_)
    obtain ⟨h1, h2⟩ := hx hmem
    exact (h1.sub h2).congr_deriv (by ring)
  obtain ⟨C0, hC⟩ := hH.const_of_ae_hasDerivAt_zero h0
  intro r hr
  have hr' : r ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact hr
  have h1 := hC r hr'
  have h2 := hC 0 left_mem_uIcc
  simp only [intervalIntegral.integral_same, sub_zero] at h2
  linarith

end IGBlueprint.Lib.ChartAC
