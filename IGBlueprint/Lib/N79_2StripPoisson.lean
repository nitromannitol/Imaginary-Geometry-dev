import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The Dirichlet problem on a vertical strip `0 < re w < m` for bounded measurable
data on the two edges: the Poisson integral. It is bounded by the bound of the data,
keeps a common period of the data, and has the data as limits at every point where
the data are continuous. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N79_2

/-- The Poisson kernel of the left edge, at distance `x` from it and height `t`. -/
def P (m x t : ℝ) : ℝ := Real.sin (π / m * x) / (2 * m * (Real.cosh (π / m * t) - Real.cos (π / m * x)))

/-- The Poisson integral of data on the left edge. -/
def V (m : ℝ) (g : ℝ → ℝ) (w : ℂ) : ℝ := ∫ s, P m w.re (w.im - s) * g s

variable {m : ℝ}

theorem integrable_exp_abs {a : ℝ} (ha : 0 < a) : Integrable fun s : ℝ => Real.exp (-(a * |s|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic ha 0).congr_fun (fun s hs => ?_) measurableSet_Iic
    simp only [abs_of_nonpos (mem_Iic.1 hs)]
    ring_nf
  · refine (exp_neg_integrableOn_Ioi 0 ha).congr_fun (fun s hs => ?_) measurableSet_Ioi
    simp only [abs_of_pos (mem_Ioi.1 hs)]
    ring_nf

theorem angle_mem (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioo 0 m) : π / m * x ∈ Ioo 0 π := by
  refine ⟨mul_pos (div_pos Real.pi_pos hm) hx.1, ?_⟩
  have h := mul_lt_mul_of_pos_left hx.2 (div_pos Real.pi_pos hm)
  rwa [div_mul_cancel₀ _ hm.ne'] at h

theorem cos_abs_lt {φ : ℝ} (h : φ ∈ Ioo 0 π) : |Real.cos φ| < 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  have h1 := Real.sin_sq_add_cos_sq φ
  have h2 : Real.cos φ ^ 2 < 1 := by nlinarith [mul_pos hs hs]
  exact (sq_lt_one_iff_abs_lt_one _).1 h2

theorem exp_abs_le_cosh (u : ℝ) : Real.exp |u| / 2 ≤ Real.cosh u := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_pos (-|u|)
  linarith

theorem den_lower {φ u : ℝ} :
    Real.exp |u| * (1 - |Real.cos φ|) / 2 ≤ Real.cosh u - Real.cos φ := by
  have h1 : (1 : ℝ) ≤ Real.cosh u := Real.one_le_cosh u
  have h2 := exp_abs_le_cosh u
  have h3 := Real.abs_cos_le_one φ
  have h4 : |Real.cos φ| ≤ |Real.cos φ| * Real.cosh u :=
    le_mul_of_one_le_right (abs_nonneg _) h1
  have h5 := le_abs_self (Real.cos φ)
  have h6 : Real.exp |u| / 2 * (1 - |Real.cos φ|) ≤ Real.cosh u * (1 - |Real.cos φ|) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

theorem den_pos (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioo 0 m) (t : ℝ) :
    0 < Real.cosh (π / m * t) - Real.cos (π / m * x) := by
  have h := cos_abs_lt (angle_mem hm hx)
  refine lt_of_lt_of_le ?_ den_lower
  have := Real.exp_pos |π / m * t|
  exact div_pos (mul_pos this (by linarith)) two_pos

theorem P_nonneg (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioo 0 m) (t : ℝ) : 0 ≤ P m x t := by
  have h := angle_mem hm hx
  exact div_nonneg (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).le
    (mul_pos (mul_pos two_pos hm) (den_pos hm hx t)).le

theorem continuous_P (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioo 0 m) : Continuous (P m x) := by
  refine continuous_const.div (by fun_prop) fun t => ?_
  exact (mul_pos (mul_pos two_pos hm) (den_pos hm hx t)).ne'

theorem P_le (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioo 0 m) (t : ℝ) :
    P m x t ≤ (m * (1 - |Real.cos (π / m * x)|))⁻¹ * Real.exp (-(π / m * |t|)) := by
  have hb : 0 < π / m := div_pos Real.pi_pos hm
  have hc : 0 < 1 - |Real.cos (π / m * x)| := by
    have := cos_abs_lt (angle_mem hm hx); linarith
  have h := den_lower (φ := π / m * x) (u := π / m * t)
  rw [abs_mul, abs_of_pos hb] at h
  have he := Real.exp_pos (π / m * |t|)
  have hD := den_pos hm hx t
  unfold P
  rw [Real.exp_neg, ← mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (mul_pos (mul_pos two_pos hm) hD) (mul_pos (mul_pos hm hc) he), one_mul]
  have h1 := Real.sin_le_one (π / m * x)
  have h2 : Real.sin (π / m * x) * (m * (1 - |Real.cos (π / m * x)|) * Real.exp (π / m * |t|)) ≤
      1 * (m * (1 - |Real.cos (π / m * x)|) * Real.exp (π / m * |t|)) :=
    mul_le_mul_of_nonneg_right h1 (mul_pos (mul_pos hm hc) he).le
  have h3 := mul_le_mul_of_nonneg_left h (mul_pos two_pos hm).le
  nlinarith

theorem integrable_P (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioo 0 m) : Integrable (P m x) := by
  have hb : 0 < π / m := div_pos Real.pi_pos hm
  refine ((integrable_exp_abs hb).const_mul (m * (1 - |Real.cos (π / m * x)|))⁻¹).mono'
    (continuous_P hm hx).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (P_nonneg hm hx t)]
  exact P_le hm hx t

/-- The harmonic measure of the whole left edge. -/
theorem integral_P (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioo 0 m) : ∫ t, P m x t = 1 - x / m := by
  set b := π / m with hbdef
  have hb : 0 < b := div_pos Real.pi_pos hm
  set a := b * x / 2 with hadef
  have hφ := angle_mem hm hx
  have ha : a ∈ Ioo 0 (π / 2) := ⟨by rw [hadef]; exact div_pos hφ.1 two_pos, by
    rw [hadef]; exact div_lt_div_of_pos_right hφ.2 two_pos⟩
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2, Real.pi_pos])
  set c := Real.cos a / Real.sin a with hcdef
  set T : ℝ → ℝ := fun s => 1 - 2 / (Real.exp (b * s) + 1) with hTdef
  set Φ : ℝ → ℝ := fun s => π⁻¹ * Real.arctan (c * T s) with hΦdef
  have hd (s : ℝ) : HasDerivAt Φ (P m x s) s := by
    have hE := Real.exp_pos (b * s)
    have hE1 : Real.exp (b * s) + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s => Real.exp (b * s) + 1) (Real.exp (b * s) * b) s := by
      have h0 : HasDerivAt (fun s => b * s) b s := by
        simpa using (hasDerivAt_id s).const_mul b
      exact h0.exp.add_const 1
    have h2 : HasDerivAt T (2 * (Real.exp (b * s) * b) / (Real.exp (b * s) + 1) ^ 2) s := by
      refine (((hasDerivAt_const s (2 : ℝ)).div h1 hE1).const_sub 1).congr_deriv ?_
      ring
    refine (((h2.const_mul c).arctan).const_mul π⁻¹).congr_deriv ?_
    have hD := den_pos hm hx s
    rw [← hbdef] at hD
    have hcos : Real.cos (b * x) = Real.cos a ^ 2 - Real.sin a ^ 2 := by
      rw [show b * x = 2 * a by rw [hadef]; ring, Real.cos_two_mul']
    have hsin : Real.sin (b * x) = 2 * Real.sin a * Real.cos a := by
      rw [show b * x = 2 * a by rw [hadef]; ring, Real.sin_two_mul]
    have hcosh : Real.cosh (b * s) = (Real.exp (b * s) + (Real.exp (b * s))⁻¹) / 2 := by
      rw [Real.cosh_eq, Real.exp_neg]
    have hbm : b * m = π := by rw [hbdef]; exact div_mul_cancel₀ _ hm.ne'
    have h1sc := Real.sin_sq_add_cos_sq a
    have hTs : T s = (Real.exp (b * s) - 1) / (Real.exp (b * s) + 1) := by
      simp only [hTdef]; field_simp; ring
    unfold P
    rw [← hbdef, hsin, hTs, hcdef, hcosh, hcos]
    rw [hcosh, hcos] at hD
    have hπ := Real.pi_ne_zero
    set E := Real.exp (b * s) with hEdef
    have hQ : E ^ 2 + 1 - 2 * E * (Real.cos a ^ 2 - Real.sin a ^ 2) ≠ 0 := by
      have h : E ^ 2 + 1 - 2 * E * (Real.cos a ^ 2 - Real.sin a ^ 2) =
          2 * E * ((E + E⁻¹) / 2 - (Real.cos a ^ 2 - Real.sin a ^ 2)) := by
        field_simp
      rw [h]
      exact (mul_pos (mul_pos two_pos hE) hD).ne'
    have hsum : 1 + (Real.cos a / Real.sin a * ((E - 1) / (E + 1))) ^ 2 =
        (E ^ 2 + 1 - 2 * E * (Real.cos a ^ 2 - Real.sin a ^ 2)) / (Real.sin a ^ 2 * (E + 1) ^ 2) := by
      rw [eq_div_iff (by positivity)]
      field_simp
      linear_combination (E ^ 2 + 1) * h1sc
    have hden : 2 * m * ((E + E⁻¹) / 2 - (Real.cos a ^ 2 - Real.sin a ^ 2)) =
        m * (E ^ 2 + 1 - 2 * E * (Real.cos a ^ 2 - Real.sin a ^ 2)) / E := by
      field_simp
    rw [hsum, hden, ← hbm]
    field_simp
  have htop : Tendsto T atTop (𝓝 1) := by
    have h : Tendsto (fun s => Real.exp (b * s) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb))
    have := (h.inv_tendsto_atTop.const_mul 2).const_sub 1
    simpa [hTdef, div_eq_mul_inv] using this
  have hbot : Tendsto T atBot (𝓝 (-1)) := by
    have h : Tendsto (fun s => Real.exp (b * s)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hb)
    have h2 := (tendsto_const_nhds (x := (2 : ℝ))).div (h.add_const 1) (by norm_num)
    have h3 := h2.const_sub 1
    norm_num at h3
    exact h3
  have hat : Real.arctan c = π / 2 - a := by
    have h : c = Real.tan (π / 2 - a) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, hcdef]
    rw [h, Real.arctan_tan (by linarith [ha.2, Real.pi_pos]) (by linarith [ha.1])]
  have h1 : Tendsto Φ atTop (𝓝 (π⁻¹ * Real.arctan (c * 1))) :=
    ((Real.continuous_arctan.tendsto _).comp (htop.const_mul c)).const_mul _
  have h2 : Tendsto Φ atBot (𝓝 (π⁻¹ * Real.arctan (c * -1))) :=
    ((Real.continuous_arctan.tendsto _).comp (hbot.const_mul c)).const_mul _
  rw [integral_of_hasDerivAt_of_tendsto hd (integrable_P hm hx) h2 h1, mul_one, mul_neg_one,
    Real.arctan_neg, hat, hadef]
  have hbm : b * m = π := by rw [hbdef]; exact div_mul_cancel₀ _ hm.ne'
  have hπ := Real.pi_ne_zero
  have hm' := hm.ne'
  rw [← hbm]
  have hb' := hb.ne'
  field_simp
  ring

theorem integrable_V (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioo 0 m) (y : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ s, |g s| ≤ C) :
    Integrable fun s => P m x (y - s) * g s := by
  refine (((integrable_P hm hx).comp_sub_left y).mul_const C).mono'
    (((continuous_P hm hx).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P_nonneg hm hx _)]
  exact mul_le_mul_of_nonneg_left (hC s) (P_nonneg hm hx _)

theorem abs_V_le (hm : 0 < m) {w : ℂ} (hw : w.re ∈ Ioo 0 m) {g : ℝ → ℝ} {C : ℝ}
    (hC : ∀ s, |g s| ≤ C) : |V m g w| ≤ C * (1 - w.re / m) := by
  have h := norm_integral_le_of_norm_le (f := fun s => P m w.re (w.im - s) * g s)
    (((integrable_P hm hw).comp_sub_left w.im).mul_const C) (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P_nonneg hm hw _)]
      exact mul_le_mul_of_nonneg_left (hC s) (P_nonneg hm hw _))
  rw [Real.norm_eq_abs, integral_mul_const, integral_sub_left_eq_self (P m w.re) volume w.im,
    integral_P hm hw, mul_comm] at h
  exact h

theorem V_periodic {g : ℝ → ℝ} {T : ℝ} (hg : Function.Periodic g T) (w : ℂ) :
    V m g (w + T * I) = V m g w := by
  have hre : (w + T * I).re = w.re := by simp
  have him : (w + T * I).im = w.im + T := by simp
  unfold V
  rw [hre, him, ← integral_add_right_eq_self
    (fun s => P m w.re (w.im + T - s) * g s) T]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [hg s, show w.im + T - (s + T) = w.im - s by ring]

/-! ### Harmonicity: the integral is the real part of a holomorphic one -/

/-- the point of the upper half plane -/
def Q (m : ℝ) (w : ℂ) (s : ℝ) : ℂ := Complex.exp (((π / m : ℝ) : ℂ) * (I * w + s))

theorem norm_Q (w : ℂ) (s : ℝ) : ‖Q m w s‖ = Real.exp (π / m * (s - w.im)) := by
  unfold Q
  rw [Complex.norm_exp, Complex.re_ofReal_mul]
  congr 2
  simp
  ring

theorem Q_im (w : ℂ) (s : ℝ) :
    (Q m w s).im = Real.exp (π / m * (s - w.im)) * Real.sin (π / m * w.re) := by
  unfold Q
  rw [Complex.exp_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have h1 : (I * w + (s : ℂ)).re = s - w.im := by simp; ring
  have h2 : (I * w + (s : ℂ)).im = w.re := by simp
  rw [h1, h2]

theorem Q_re (w : ℂ) (s : ℝ) :
    (Q m w s).re = Real.exp (π / m * (s - w.im)) * Real.cos (π / m * w.re) := by
  unfold Q
  rw [Complex.exp_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have h1 : (I * w + (s : ℂ)).re = s - w.im := by simp; ring
  have h2 : (I * w + (s : ℂ)).im = w.re := by simp
  rw [h1, h2]

theorem normSq_Q_sub (w : ℂ) (s : ℝ) :
    Complex.normSq (Q m w s - 1) = 2 * Real.exp (π / m * (s - w.im)) *
      (Real.cosh (π / m * (w.im - s)) - Real.cos (π / m * w.re)) := by
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    sub_zero, Q_re, Q_im, Real.cosh_eq]
  have h1 : Real.exp (-(π / m * (w.im - s))) = Real.exp (π / m * (s - w.im)) := by
    congr 1; ring
  have h2 : Real.exp (π / m * (w.im - s)) = (Real.exp (π / m * (s - w.im)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [h1, h2]
  have h3 := Real.sin_sq_add_cos_sq (π / m * w.re)
  have h4 := (Real.exp_pos (π / m * (s - w.im))).ne'
  generalize Real.exp (π / m * (s - w.im)) = E at h4 ⊢
  generalize π / m * w.re = t at h3 ⊢
  have hE : E * E⁻¹ = 1 := mul_inv_cancel₀ h4
  linear_combination E ^ 2 * h3 - hE

theorem Q_ne (hm : 0 < m) {w : ℂ} (hw : w.re ∈ Ioo 0 m) (s : ℝ) : Q m w s - 1 ≠ 0 := by
  refine Complex.normSq_pos.1 ?_
  rw [normSq_Q_sub]
  exact mul_pos (mul_pos two_pos (Real.exp_pos _)) (den_pos hm hw _)

theorem normSq_lower (w : ℂ) (s : ℝ) (hm : 0 < m) :
    Real.exp (π / m * (s - w.im)) * Real.exp (π / m * |w.im - s|) *
      (1 - |Real.cos (π / m * w.re)|) ≤ Complex.normSq (Q m w s - 1) := by
  have h := den_lower (φ := π / m * w.re) (u := π / m * (w.im - s))
  rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hm)] at h
  rw [normSq_Q_sub]
  have := mul_le_mul_of_nonneg_left h
    (mul_pos two_pos (Real.exp_pos (π / m * (s - w.im)))).le
  nlinarith

/-- the constant taken off to make the integral converge -/
def cst (s : ℝ) : ℂ := if s < 0 then -I else I

def K (m : ℝ) (w : ℂ) (s : ℝ) : ℂ := I * (Q m w s + 1) / (Q m w s - 1) - cst s

theorem re_K (hm : 0 < m) {w : ℂ} (hw : w.re ∈ Ioo 0 m) (s : ℝ) :
    (K m w s).re = 2 * m * P m w.re (w.im - s) := by
  have hc : (cst s).re = 0 := by unfold cst; split_ifs <;> simp
  have hD := den_pos hm hw (w.im - s)
  have h0 : (I * (Q m w s + 1) / (Q m w s - 1)).re =
      2 * (Q m w s).im / Complex.normSq (Q m w s - 1) := by
    rw [Complex.div_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    ring
  unfold K
  rw [Complex.sub_re, hc, sub_zero, h0, Q_im, normSq_Q_sub]
  unfold P
  have := (Real.exp_pos (π / m * (s - w.im))).ne'
  have := hD.ne'
  have := hm.ne'
  field_simp

theorem norm_K_le (hm : 0 < m) {w : ℂ} (hw : w.re ∈ Ioo 0 m) (s : ℝ) :
    ‖K m w s‖ ≤ 2 / Real.sqrt (1 - |Real.cos (π / m * w.re)|) *
      Real.exp (π / m / 2 * |w.im|) * Real.exp (-(π / m / 2 * |s|)) := by
  set b := π / m with hbdef
  have hb : 0 < b := div_pos Real.pi_pos hm
  set c := 1 - |Real.cos (b * w.re)| with hcdef
  have hc : 0 < c := by
    have := cos_abs_lt (angle_mem hm hw); rw [← hbdef] at this; linarith
  have hQ := Q_ne hm hw s
  set r := Real.exp (b * (s - w.im)) with hr
  have hrq : ‖Q m w s‖ = r := by rw [norm_Q]
  have hlow : r * Real.exp (b * |w.im - s|) * c ≤ ‖Q m w s - 1‖ ^ 2 := by
    rw [Complex.sq_norm]; exact normSq_lower w s hm
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hN : 0 < ‖Q m w s - 1‖ := norm_pos_iff.2 hQ
  -- the two cases give `2 * ρ / ‖Q - 1‖` with `ρ` equal to `r` or `1`
  have key (ρ : ℝ) (hρ : 0 ≤ ρ) (hρr : ρ ^ 2 ≤ r * Real.exp (b * |w.im - s|) *
      (Real.exp (b / 2 * |w.im|) * Real.exp (-(b / 2 * |s|))) ^ 2) :
      2 * ρ / ‖Q m w s - 1‖ ≤
        2 / Real.sqrt c * Real.exp (b / 2 * |w.im|) * Real.exp (-(b / 2 * |s|)) := by
    set E := Real.exp (b / 2 * |w.im|) * Real.exp (-(b / 2 * |s|)) with hE
    have hE0 : 0 < E := by positivity
    have h : ρ * Real.sqrt c ≤ E * ‖Q m w s - 1‖ := by
      refine (sq_le_sq₀ (mul_nonneg hρ hsc.le) (mul_pos hE0 hN).le).1 ?_
      rw [mul_pow, mul_pow, hsq]
      calc ρ ^ 2 * c ≤ r * Real.exp (b * |w.im - s|) * E ^ 2 * c :=
            mul_le_mul_of_nonneg_right hρr hc.le
        _ = E ^ 2 * (r * Real.exp (b * |w.im - s|) * c) := by ring
        _ ≤ E ^ 2 * ‖Q m w s - 1‖ ^ 2 := mul_le_mul_of_nonneg_left hlow (sq_nonneg _)
    rw [mul_assoc, ← hE, div_le_iff₀ hN, div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ hsc]
    nlinarith
  have hE2 : (Real.exp (b / 2 * |w.im|) * Real.exp (-(b / 2 * |s|))) ^ 2 =
      Real.exp (b * |w.im| - b * |s|) := by
    rw [← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
  unfold K cst
  split_ifs with hs
  · have h : I * (Q m w s + 1) / (Q m w s - 1) - -I = 2 * I * Q m w s / (Q m w s - 1) := by
      field_simp; ring
    rw [h, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, hrq, Complex.norm_ofNat]
    refine key r (Real.exp_pos _).le ?_
    rw [hE2, sq, hr, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h1 := le_abs_self (s - w.im)
    rw [abs_sub_comm] at h1
    have h2 := neg_le_abs w.im
    rw [abs_of_neg hs]
    have h3 : b * (s - w.im) ≤ b * |w.im - s| := mul_le_mul_of_nonneg_left h1 hb.le
    have h4 : b * -w.im ≤ b * |w.im| := mul_le_mul_of_nonneg_left h2 hb.le
    have h5 : 0 ≤ b * |w.im - s| := mul_nonneg hb.le (abs_nonneg _)
    linarith
  · have h : I * (Q m w s + 1) / (Q m w s - 1) - I = 2 * I * 1 / (Q m w s - 1) := by
      field_simp; ring
    rw [h, norm_div, norm_mul, norm_mul, Complex.norm_I, norm_one, mul_one, mul_one,
      Complex.norm_ofNat]
    have := key 1 zero_le_one ?_
    · simpa using this
    rw [hE2, one_pow, hr, ← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
    have h1 := le_abs_self (w.im - s)
    have h2 := le_abs_self w.im
    rw [abs_of_nonneg (not_lt.1 hs)]
    have h3 : b * (w.im - s) ≤ b * |w.im - s| := mul_le_mul_of_nonneg_left h1 hb.le
    have h4 : b * w.im ≤ b * |w.im| := mul_le_mul_of_nonneg_left h2 hb.le
    have h5 : 0 ≤ b * |w.im - s| := mul_nonneg hb.le (abs_nonneg _)
    linarith

theorem hasDerivAt_K (hm : 0 < m) {w : ℂ} (hw : w.re ∈ Ioo 0 m) (s : ℝ) :
    HasDerivAt (fun w => K m w s)
      (2 * ((π / m : ℝ) : ℂ) * Q m w s / (Q m w s - 1) ^ 2) w := by
  have hQ : HasDerivAt (fun w => Q m w s) (Q m w s * (((π / m : ℝ) : ℂ) * I)) w := by
    have h : HasDerivAt (fun w : ℂ => ((π / m : ℝ) : ℂ) * (I * w + s)) (((π / m : ℝ) : ℂ) * I) w := by
      simpa using (((hasDerivAt_id w).const_mul I).add_const (s : ℂ)).const_mul ((π / m : ℝ) : ℂ)
    exact h.cexp
  have hne := Q_ne hm hw s
  refine ((((hQ.add_const 1).const_mul I).div (hQ.sub_const 1) hne).sub_const (cst s)).congr_deriv ?_
  congr 1
  linear_combination (-2 * ((π / m : ℝ) : ℂ) * Q m w s) * Complex.I_mul_I

theorem norm_dK_le (hm : 0 < m) {w : ℂ} (hw : w.re ∈ Ioo 0 m) (s : ℝ) :
    ‖2 * ((π / m : ℝ) : ℂ) * Q m w s / (Q m w s - 1) ^ 2‖ ≤
      2 * (π / m) / (1 - |Real.cos (π / m * w.re)|) *
        Real.exp (π / m * |w.im|) * Real.exp (-(π / m * |s|)) := by
  set b := π / m with hbdef
  have hb : 0 < b := div_pos Real.pi_pos hm
  set c := 1 - |Real.cos (b * w.re)| with hcdef
  have hc : 0 < c := by
    have := cos_abs_lt (angle_mem hm hw); rw [← hbdef] at this; linarith
  have hlow : Real.exp (b * (s - w.im)) * Real.exp (b * |w.im - s|) * c ≤ ‖Q m w s - 1‖ ^ 2 := by
    rw [Complex.sq_norm]; exact normSq_lower w s hm
  have hN : 0 < ‖Q m w s - 1‖ ^ 2 := pow_pos (norm_pos_iff.2 (Q_ne hm hw s)) 2
  have h1 : 1 ≤ Real.exp (b * |w.im - s|) * Real.exp (b * |w.im|) * Real.exp (-(b * |s|)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
    have h := abs_sub_abs_le_abs_sub s w.im
    rw [abs_sub_comm s] at h
    have h2 : b * (|s| - |w.im|) ≤ b * |w.im - s| := mul_le_mul_of_nonneg_left h hb.le
    nlinarith
  have hQn : ‖Q m w s‖ = Real.exp (b * (s - w.im)) := by rw [norm_Q]
  rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hb.le, hQn, div_le_iff₀ hN]
  have h3 : Real.exp (b * (s - w.im)) * c ≤
      Real.exp (b * |w.im|) * Real.exp (-(b * |s|)) * ‖Q m w s - 1‖ ^ 2 := by
    calc Real.exp (b * (s - w.im)) * c = Real.exp (b * (s - w.im)) * c * 1 := by ring
      _ ≤ Real.exp (b * (s - w.im)) * c *
          (Real.exp (b * |w.im - s|) * Real.exp (b * |w.im|) * Real.exp (-(b * |s|))) :=
          mul_le_mul_of_nonneg_left h1 (mul_pos (Real.exp_pos _) hc).le
      _ = Real.exp (b * |w.im|) * Real.exp (-(b * |s|)) *
          (Real.exp (b * (s - w.im)) * Real.exp (b * |w.im - s|) * c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3 (div_pos (mul_pos two_pos hb) hc).le
  calc 2 * b * Real.exp (b * (s - w.im))
      = 2 * b / c * (Real.exp (b * (s - w.im)) * c) := by field_simp
    _ ≤ 2 * b / c * (Real.exp (b * |w.im|) * Real.exp (-(b * |s|)) * ‖Q m w s - 1‖ ^ 2) := h4
    _ = _ := by ring

theorem measurable_cst : Measurable cst :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem measurable_K (w : ℂ) : Measurable (K m w) := by
  have h : Measurable (Q m w) := (by unfold Q; fun_prop : Continuous (Q m w)).measurable
  exact ((measurable_const.mul (h.add_const 1)).div (h.sub_const 1)).sub measurable_cst

def F (m : ℝ) (g : ℝ → ℝ) (w : ℂ) : ℂ := ∫ s, K m w s * g s

theorem integrable_F (hm : 0 < m) {w : ℂ} (hw : w.re ∈ Ioo 0 m) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ s, |g s| ≤ C) : Integrable fun s => K m w s * g s := by
  have hb : 0 < π / m / 2 := div_pos (div_pos Real.pi_pos hm) two_pos
  refine (((integrable_exp_abs hb).const_mul (2 / Real.sqrt (1 - |Real.cos (π / m * w.re)|) *
    Real.exp (π / m / 2 * |w.im|))).mul_const C).mono'
    ((measurable_K w).mul (Complex.measurable_ofReal.comp hg)).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (norm_K_le hm hw s) (hC s) (abs_nonneg _) (by positivity)

theorem re_F (hm : 0 < m) {w : ℂ} (hw : w.re ∈ Ioo 0 m) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ s, |g s| ≤ C) : (F m g w).re = 2 * m * V m g w := by
  have h := integral_re (integrable_F hm hw hg hC)
  simp only [RCLike.re_to_complex] at h
  unfold F V
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [Complex.re_mul_ofReal, re_K hm hw, mul_assoc]

theorem differentiableAt_F (hm : 0 < m) {w : ℂ} (hw : w.re ∈ Ioo 0 m) {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ s, |g s| ≤ C) : DifferentiableAt ℂ (F m g) w := by
  have hb : 0 < π / m := div_pos Real.pi_pos hm
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set c : ℂ → ℝ := fun z => 1 - |Real.cos (π / m * z.re)| with hc
  have hcw : 0 < c w := by
    have := cos_abs_lt (angle_mem hm hw); simp only [hc]; linarith
  have hcont : Continuous c := by simp only [hc]; fun_prop
  set S : Set ℂ := {z | z.re ∈ Ioo 0 m ∧ c w / 2 < c z ∧ |z.im| < |w.im| + 1} with hS
  have hSo : IsOpen S :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter
      ((isOpen_lt continuous_const hcont).inter
        (isOpen_lt (Complex.continuous_im.abs) continuous_const))
  have hwS : w ∈ S := ⟨hw, half_lt_self hcw, lt_add_one _⟩
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ)
    (F := fun z s => K m z s * g s)
    (F' := fun z s => 2 * ((π / m : ℝ) : ℂ) * Q m z s / (Q m z s - 1) ^ 2 * g s)
    (x₀ := w) (s := S)
    (bound := fun s => 2 * (π / m) / (c w / 2) * Real.exp (π / m * (|w.im| + 1)) *
      Real.exp (-(π / m * |s|)) * C)
    (hSo.mem_nhds hwS)
    (Eventually.of_forall fun z =>
      ((measurable_K z).mul (Complex.measurable_ofReal.comp hg)).aestronglyMeasurable)
    (integrable_F hm hw hg hC)
    (by
      have hQm : Measurable (Q m w) := (by unfold Q; fun_prop : Continuous (Q m w)).measurable
      exact (((measurable_const.mul hQm).div ((hQm.sub_const 1).pow_const 2)).mul
        (Complex.measurable_ofReal.comp hg)).aestronglyMeasurable)
    (Eventually.of_forall fun s z hz => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul ((norm_dK_le hm hz.1 s).trans ?_) (hC s) (abs_nonneg _) (by positivity)
      have h1 : 2 * (π / m) / c z ≤ 2 * (π / m) / (c w / 2) :=
        div_le_div_of_nonneg_left (mul_pos two_pos hb).le (half_pos hcw) hz.2.1.le
      have h2 : Real.exp (π / m * |z.im|) ≤ Real.exp (π / m * (|w.im| + 1)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hz.2.2.le hb.le)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h2 (Real.exp_pos _).le
          (div_pos (mul_pos two_pos hb) (half_pos hcw)).le) (Real.exp_pos _).le)
    (((integrable_exp_abs hb).const_mul _).mul_const C)
    (Eventually.of_forall fun s z hz => (hasDerivAt_K hm hz.1 s).mul_const _)
  exact h.2.differentiableAt

theorem harmonicOnNhd_V (hm : 0 < m) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ s, |g s| ≤ C) :
    InnerProductSpace.HarmonicOnNhd (V m g) {z : ℂ | z.re ∈ Ioo 0 m} := by
  intro w hw
  have hU : IsOpen {z : ℂ | z.re ∈ Ioo 0 m} := isOpen_Ioo.preimage Complex.continuous_re
  have ha : AnalyticAt ℂ (F m g) w := by
    refine DifferentiableOn.analyticAt (s := {z : ℂ | z.re ∈ Ioo 0 m})
      (fun z hz => (differentiableAt_F hm hz hg hC).differentiableWithinAt) (hU.mem_nhds hw)
  have h := ha.harmonicAt_re.const_smul (c := (2 * m)⁻¹)
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
  filter_upwards [hU.mem_nhds hw] with z hz
  change (2 * m)⁻¹ * (F m g z).re = V m g z
  rw [re_F hm hz hg hC, inv_mul_cancel_left₀ (mul_pos two_pos hm).ne']

/-! ### The boundary values -/

theorem tendsto_V (hm : 0 < m) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ s, |g s| ≤ C)
    {y : ℝ} (hy : ContinuousAt g y) :
    Tendsto (fun x : ℝ => V m g (x + y * I)) (𝓝[>] 0) (𝓝 (g y)) := by
  have hb : 0 < π / m := div_pos Real.pi_pos hm
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.1 hy (ε / 4) (by linarith)
  set κ := (1 - (Real.cosh (π / m * δ))⁻¹) / 2 with hκ
  have hch : 1 < Real.cosh (π / m * δ) := Real.one_lt_cosh.2 (mul_pos hb hδ).ne'
  have hκ0 : 0 < κ := by
    have := inv_lt_one_of_one_lt₀ hch
    rw [hκ]; linarith
  set J := ∫ s : ℝ, Real.exp (-(π / m * |s|)) with hJ
  -- the far part is small
  have hfar : Tendsto (fun x : ℝ => 2 * C * (Real.sin (π / m * x) / (2 * m * κ)) * J)
      (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun x : ℝ => 2 * C * (Real.sin (π / m * x) / (2 * m * κ)) * J := by
      fun_prop
    have h0 := h.tendsto 0
    simp only [mul_zero, Real.sin_zero, zero_div, zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlin : Tendsto (fun x : ℝ => C * (x / m)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun x : ℝ => C * (x / m) := by fun_prop
    have h0 := h.tendsto 0
    simp only [zero_div, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  filter_upwards [hfar.eventually_lt_const (show 0 < ε / 4 by linarith),
    hlin.eventually_lt_const (show 0 < ε / 4 by linarith),
    Ioo_mem_nhdsGT hm] with x hx1 hx2 hx
  have hre : ((x : ℂ) + y * I).re = x := by simp
  have him : ((x : ℂ) + y * I).im = y := by simp
  have hw : ((x : ℂ) + y * I).re ∈ Ioo 0 m := by rwa [hre]
  have hsin : 0 ≤ Real.sin (π / m * x) :=
    (Real.sin_pos_of_pos_of_lt_pi (angle_mem hm hx).1 (angle_mem hm hx).2).le
  set A := Real.sin (π / m * x) / (2 * m * κ) with hA
  have hA0 : 0 ≤ A := div_nonneg hsin (mul_pos (mul_pos two_pos hm) hκ0).le
  have hbound (s : ℝ) : ‖P m x (y - s) * (g s - g y)‖ ≤
      ε / 4 * P m x (y - s) + 2 * C * A * Real.exp (-(π / m * |y - s|)) := by
    have hP := P_nonneg hm hx (y - s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP]
    have h2C : |g s - g y| ≤ 2 * C := by
      have := abs_sub (g s) (g y); have := hC s; have := hC y; linarith
    have hpos : 0 ≤ 2 * C * A * Real.exp (-(π / m * |y - s|)) :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hC0) hA0) (Real.exp_pos _).le
    rcases lt_or_ge (|y - s|) δ with h | h
    · have hs : |g s - g y| ≤ ε / 4 := by
        have := hgδ (x := s) (by rwa [Real.dist_eq, abs_sub_comm])
        rw [Real.dist_eq] at this
        exact this.le
      calc P m x (y - s) * |g s - g y| ≤ P m x (y - s) * (ε / 4) := mul_le_mul_of_nonneg_left hs hP
        _ = ε / 4 * P m x (y - s) := by ring
        _ ≤ _ := le_add_of_nonneg_right hpos
    · have hPle : P m x (y - s) ≤ A * Real.exp (-(π / m * |y - s|)) := by
        set u := π / m * (y - s) with hu
        have hu' : |u| = π / m * |y - s| := by rw [hu, abs_mul, abs_of_pos hb]
        have hmono : Real.cosh (π / m * δ) ≤ Real.cosh u := by
          rw [Real.cosh_le_cosh, abs_of_pos (mul_pos hb hδ), hu']
          exact mul_le_mul_of_nonneg_left h hb.le
        have hden : Real.exp |u| * κ ≤ Real.cosh u - Real.cos (π / m * x) := by
          have h1 := exp_abs_le_cosh u
          have h2 : 1 ≤ Real.cosh u * (Real.cosh (π / m * δ))⁻¹ := by
            rw [← div_eq_mul_inv, one_le_div (by linarith)]; exact hmono
          have h3 := Real.cos_le_one (π / m * x)
          have h4 : Real.exp |u| / 2 * (2 * κ) ≤ Real.cosh u * (2 * κ) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
          have h5 : Real.cosh u * (2 * κ) =
              Real.cosh u - Real.cosh u * (Real.cosh (π / m * δ))⁻¹ := by rw [hκ]; ring
          nlinarith
        have hE := Real.exp_pos |u|
        unfold P
        rw [← hu, ← hu', Real.exp_neg, hA, ← div_eq_mul_inv, div_div]
        refine div_le_div_of_nonneg_left hsin (mul_pos (mul_pos (mul_pos two_pos hm) hκ0) hE) ?_
        have := mul_le_mul_of_nonneg_left hden (mul_pos two_pos hm).le
        nlinarith
      calc P m x (y - s) * |g s - g y| ≤ A * Real.exp (-(π / m * |y - s|)) * (2 * C) :=
            mul_le_mul hPle h2C (abs_nonneg _) (mul_nonneg hA0 (Real.exp_pos _).le)
        _ = 2 * C * A * Real.exp (-(π / m * |y - s|)) := by ring
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by linarith) hP)
  have hI1 : Integrable fun s => ε / 4 * P m x (y - s) :=
    ((integrable_P hm hx).comp_sub_left y).const_mul _
  have hI2 : Integrable fun s => 2 * C * A * Real.exp (-(π / m * |y - s|)) :=
    ((integrable_exp_abs hb).comp_sub_left y).const_mul _
  have hmain := norm_integral_le_of_norm_le (f := fun s => P m x (y - s) * (g s - g y))
    (hI1.add hI2) (Eventually.of_forall hbound)
  have hR : ∫ s, (ε / 4 * P m x (y - s) + 2 * C * A * Real.exp (-(π / m * |y - s|))) =
      ε / 4 * (1 - x / m) + 2 * C * A * J := by
    rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul,
      integral_sub_left_eq_self (P m x) volume y,
      integral_sub_left_eq_self (fun s : ℝ => Real.exp (-(π / m * |s|))) volume y,
      integral_P hm hx]
  have hL : ∫ s, P m x (y - s) * (g s - g y) =
      V m g (x + y * I) - g y * (1 - x / m) := by
    unfold V
    rw [hre, him]
    simp_rw [mul_sub]
    rw [integral_sub (integrable_V hm hx y hg hC)
      (((integrable_P hm hx).comp_sub_left y).mul_const _), integral_mul_const,
      integral_sub_left_eq_self (P m x) volume y, integral_P hm hx]
    ring
  simp only [Pi.add_apply] at hmain
  rw [hR, hL, Real.norm_eq_abs] at hmain
  have hxm : 0 ≤ x / m := div_nonneg hx.1.le hm.le
  have h1 : ε / 4 * (1 - x / m) ≤ ε / 4 := by nlinarith
  have h2 : |g y * (x / m)| ≤ C * (x / m) := by
    rw [abs_mul, abs_of_nonneg hxm]
    exact mul_le_mul_of_nonneg_right (hC y) hxm
  have h3 := abs_add_le (V m g (x + y * I) - g y * (1 - x / m)) (-(g y * (x / m)))
  rw [abs_neg, show V m g (x + y * I) - g y * (1 - x / m) + -(g y * (x / m)) =
    V m g (x + y * I) - g y by ring] at h3
  rw [Real.dist_eq]
  linarith

/-- **The Dirichlet problem on the strip.** -/
theorem exists_strip_harmonic (hm : 0 < m) {gL gR : ℝ → ℝ} (hL : Measurable gL)
    (hR : Measurable gR) {C : ℝ} (hbL : ∀ s, |gL s| ≤ C) (hbR : ∀ s, |gR s| ≤ C) {T : ℝ}
    (hpL : Function.Periodic gL T) (hpR : Function.Periodic gR T) :
    ∃ u : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd u {z : ℂ | z.re ∈ Ioo 0 m} ∧
      (∀ z, u (z + T * I) = u z) ∧ (∀ z : ℂ, z.re ∈ Ioo 0 m → |u z| ≤ C) ∧
      (∀ y, ContinuousAt gL y → Tendsto (fun x : ℝ => u (x + y * I)) (𝓝[>] 0) (𝓝 (gL y))) ∧
      (∀ y, ContinuousAt gR y → Tendsto (fun x : ℝ => u (x + y * I)) (𝓝[<] m) (𝓝 (gR y))) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hbL 0)
  set h : ℝ → ℝ := fun s => gR (-s) with hh
  have hh1 : Measurable h := hR.comp measurable_neg
  have hh2 : ∀ s, |h s| ≤ C := fun s => hbR _
  have hh3 : Function.Periodic h T := fun s => by
    simp only [hh]
    rw [neg_add, ← sub_eq_add_neg]
    exact hpR.sub_eq _
  have hmem {z : ℂ} (hz : z.re ∈ Ioo 0 m) : ((m : ℂ) - z).re ∈ Ioo 0 m := by
    rw [Complex.sub_re, Complex.ofReal_re]
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hrefl : InnerProductSpace.HarmonicOnNhd (fun z => V m h ((m : ℂ) - z))
      {z : ℂ | z.re ∈ Ioo 0 m} := by
    intro z hz
    have hw := hmem hz
    have hU : IsOpen {z : ℂ | z.re ∈ Ioo 0 m} := isOpen_Ioo.preimage Complex.continuous_re
    have ha : AnalyticAt ℂ (fun z => F m h ((m : ℂ) - z)) z := by
      refine DifferentiableOn.analyticAt (s := {z : ℂ | z.re ∈ Ioo 0 m})
        (fun v hv => ?_) (hU.mem_nhds hz)
      exact ((differentiableAt_F hm (hmem hv) hh1 hh2).comp v
        (differentiableAt_id.const_sub _)).differentiableWithinAt
    have ha' := ha.harmonicAt_re.const_smul (c := (2 * m)⁻¹)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha'
    filter_upwards [hU.mem_nhds hz] with v hv
    change (2 * m)⁻¹ * (F m h ((m : ℂ) - v)).re = V m h ((m : ℂ) - v)
    rw [re_F hm (hmem hv) hh1 hh2, inv_mul_cancel_left₀ (mul_pos two_pos hm).ne']
  have hbd {z : ℂ} (hz : z.re ∈ Ioo 0 m) : |V m h ((m : ℂ) - z)| ≤ C * (z.re / m) := by
    have := abs_V_le hm (hmem hz) hh2
    rw [Complex.sub_re, Complex.ofReal_re, sub_div, div_self hm.ne', sub_sub_cancel] at this
    exact this
  refine ⟨fun z => V m gL z + V m h ((m : ℂ) - z),
    fun z hz => (harmonicOnNhd_V hm hL hbL z hz).add (hrefl z hz), fun z => ?_, fun z hz => ?_,
    fun y hy => ?_, fun y hy => ?_⟩
  · have h2 : (m : ℂ) - (z + T * I) + T * I = (m : ℂ) - z := by ring
    have h3 := V_periodic (m := m) hh3 ((m : ℂ) - (z + T * I))
    rw [h2] at h3
    dsimp only
    rw [V_periodic hpL, ← h3]
  · have h1 := abs_V_le hm hz hbL
    have h2 := hbd hz
    refine (abs_add_le _ _).trans ?_
    nlinarith
  · have hzero : Tendsto (fun x : ℝ => V m h ((m : ℂ) - (x + y * I))) (𝓝[>] 0) (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ => C * (x / m)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun x : ℝ => C * (x / m) := by fun_prop
        have h0 := hc.tendsto 0
        simp only [zero_div, mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlin
      filter_upwards [Ioo_mem_nhdsGT hm] with x hx
      have h := hbd (z := x + y * I) (by simpa using hx)
      simpa using h
    have := (tendsto_V hm hL hbL hy).add hzero
    rwa [add_zero] at this
  · have hsub : Tendsto (fun x : ℝ => m - x) (𝓝[<] m) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun x : ℝ => m - x) (𝓝 m) (𝓝 0) :=
          (continuous_const.sub continuous_id : Continuous fun x : ℝ => m - x).tendsto' m 0
            (sub_self m)
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.2 (mem_Iio.1 hx)
    have hzero : Tendsto (fun x : ℝ => V m gL (x + y * I)) (𝓝[<] m) (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ => C * (1 - x / m)) (𝓝[<] m) (𝓝 0) := by
        have hc : Continuous fun x : ℝ => C * (1 - x / m) := by fun_prop
        have h0 := hc.tendsto m
        rw [div_self hm.ne', sub_self, mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlin
      filter_upwards [Ioo_mem_nhdsLT hm] with x hx
      have h := abs_V_le hm (w := x + y * I) (by simpa using hx) hbL
      simpa using h
    have hcont : ContinuousAt h (-y) := by
      have h1 : ContinuousAt gR (- -y) := by rwa [neg_neg]
      exact h1.comp continuousAt_neg
    have hmain := (tendsto_V hm hh1 hh2 hcont).comp hsub
    rw [show h (-y) = gR y by simp only [hh, neg_neg]] at hmain
    have := hzero.add hmain
    rw [zero_add] at this
    refine this.congr fun x => ?_
    have h1 : (m : ℂ) - (x + y * I) = ((m - x : ℝ) : ℂ) + (-y : ℝ) * I := by
      push_cast; ring
    simp only [Function.comp_apply, h1]

#print axioms exists_strip_harmonic

end IGBlueprint.Lib.N79_2
