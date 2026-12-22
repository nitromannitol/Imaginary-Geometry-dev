import IGBlueprint.Lib.ExtMillerWuPath
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Miller–Wu, boundary dimension: comparison of derivatives before the approach

`gp = g'`, `qq = g'/(g - V)`. While `(y - x) qq` is small the derivatives at `x` and `y` are
comparable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.ExtMillerWu

/-- `g'(x)`. -/
def gp (w : ℝ → ℝ) (δ x s : ℝ) : ℝ := Real.exp (-Id w δ x x s)

/-- `g(x) - V`. -/
def cc (w T : ℝ → ℝ) (δ x s : ℝ) : ℝ := x * Real.exp (-Ic w T δ x s)

/-- `g(y) - g(x)`. -/
def dd (w : ℝ → ℝ) (δ x y s : ℝ) : ℝ := (y - x) * Real.exp (-Id w δ x y s)

/-- `g'(x)/(g(x) - V)`. -/
def qq (w T : ℝ → ℝ) (δ x s : ℝ) : ℝ := gp w δ x s / cc w T δ x s

section

variable {w T V : ℝ → ℝ} {δ x y t s : ℝ}

theorem gp_pos (w : ℝ → ℝ) (δ x s : ℝ) : 0 < gp w δ x s := Real.exp_pos _

theorem cc_pos (w T : ℝ → ℝ) (δ s : ℝ) (hx : 0 < x) : 0 < cc w T δ x s :=
  mul_pos hx (Real.exp_pos _)

theorem dd_pos (w : ℝ → ℝ) (δ s : ℝ) (hxy : x < y) : 0 < dd w δ x y s :=
  mul_pos (sub_pos.2 hxy) (Real.exp_pos _)

theorem qq_pos (w T : ℝ → ℝ) (δ s : ℝ) (hx : 0 < x) : 0 < qq w T δ x s :=
  div_pos (gp_pos _ _ _ _) (cc_pos _ _ _ _ hx)

theorem fl_pos (w : ℝ → ℝ) (hδ : 0 < δ) (x s : ℝ) : 0 < fl w δ x s := hδ.trans_le (le_fl _ _ _ _)

theorem Reg.cc_eq (hp : Pth w T V) (hδ : 0 < δ) (h : Reg w δ x t) (hs : s ∈ Icc 0 t) :
    cc w T δ x s = fl w δ x s - T s := (h.c_eq hp hδ hs).symm

theorem Reg.dd_eq (hw : Continuous w) (hδ : 0 < δ) (h : Reg w δ x t) (hxy : x ≤ y)
    (hs : s ∈ Icc 0 t) : dd w δ x y s = fl w δ y s - fl w δ x s := (h.D_eq hw hδ hxy hs).symm

/-- `g'` increases in the starting point: lower bound of the distance. -/
theorem Reg.le_dd (hw : Continuous w) (hδ : 0 < δ) (h : Reg w δ x t) (hxy : x < y)
    (hs : s ∈ Icc 0 t) : (y - x) * gp w δ x s ≤ dd w δ x y s := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (sub_pos.2 hxy).le
  refine intervalIntegral.integral_mono_on hs.1 (ii_of_cont (cont_inv2 hw hδ x y) _ _)
    (ii_of_cont (cont_inv2 hw hδ x x) _ _) fun u hu => ?_
  have h1 := fl_pos w hδ x u
  have h2 := h.fl_lt hw hδ hxy ⟨hu.1, hu.2.trans hs.2⟩
  exact div_le_div_of_nonneg_left zero_le_two (mul_pos h1 h1) (mul_le_mul_of_nonneg_left h2.le h1.le)

theorem Reg.dd_le (hw : Continuous w) (hδ : 0 < δ) (h : Reg w δ x t) (hxy : x < y)
    (hs : s ∈ Icc 0 t) : dd w δ x y s ≤ (y - x) * gp w δ y s := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (sub_pos.2 hxy).le
  refine intervalIntegral.integral_mono_on hs.1 (ii_of_cont (cont_inv2 hw hδ y y) _ _)
    (ii_of_cont (cont_inv2 hw hδ x y) _ _) fun u hu => ?_
  have h1 := fl_pos w hδ x u
  have h2 := h.fl_lt hw hδ hxy ⟨hu.1, hu.2.trans hs.2⟩
  exact div_le_div_of_nonneg_left zero_le_two (mul_pos h1 (h1.trans h2))
    (mul_le_mul_of_nonneg_right h2.le (h1.trans h2).le)

/-- The rate of `log qq`. -/
def ri (w T : ℝ → ℝ) (δ x u : ℝ) : ℝ := 2 / (fl w δ x u * T u) - 2 / (fl w δ x u * fl w δ x u)

theorem Pth.ii_ri (hp : Pth w T V) (hδ : 0 < δ) (x : ℝ) (hs : 0 ≤ s) :
    IntervalIntegrable (ri w T δ x) volume 0 s :=
  (hp.ii_bT hδ x hs).sub (ii_of_cont (cont_inv2 hp.wc hδ x x) _ _)

theorem Pth.qq_exp (hp : Pth w T V) (hδ : 0 < δ) (x : ℝ) (hs : 0 ≤ s) :
    qq w T δ x s = x⁻¹ * Real.exp (∫ u in (0 : ℝ)..s, ri w T δ x u) := by
  have : ∫ u in (0 : ℝ)..s, ri w T δ x u = Ic w T δ x s - Id w δ x x s :=
    intervalIntegral.integral_sub (hp.ii_bT hδ x hs) (ii_of_cont (cont_inv2 hp.wc hδ x x) _ _)
  rw [this, qq, gp, cc, sub_eq_add_neg, Real.exp_add, Real.exp_neg (Ic w T δ x s), div_eq_mul_inv,
    mul_inv, inv_inv]
  ring

theorem Pth.qq_int (hp : Pth w T V) (hδ : 0 < δ) (x : ℝ) (hs : 0 ≤ s) :
    qq w T δ x s = x⁻¹ + ∫ u in (0 : ℝ)..s, ri w T δ x u * qq w T δ x u := by
  rw [hp.qq_exp hδ x hs, exp_prim hs (hp.ii_ri hδ x hs), mul_add, mul_one,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hs] at hu
  show _ = _ * _
  rw [hp.qq_exp hδ x hu.1]; ring

theorem Pth.ii_riqq (hp : Pth w T V) (hδ : 0 < δ) (x : ℝ) (hs : 0 ≤ s) :
    IntervalIntegrable (fun u => ri w T δ x u * qq w T δ x u) volume 0 s := by
  have hc : ContinuousOn (qq w T δ x) (uIcc 0 s) := by
    have : ContinuousOn (fun s => x⁻¹ * Real.exp (∫ u in (0 : ℝ)..s, ri w T δ x u)) (uIcc 0 s) :=
      continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (intervalIntegral.continuousOn_primitive_interval' (hp.ii_ri hδ x hs) left_mem_uIcc))
    refine this.congr fun u hu => ?_
    rw [uIcc_of_le hs] at hu
    exact hp.qq_exp hδ x hu.1
  exact (hp.ii_ri hδ x hs).mul_continuousOn hc

theorem Reg.T_lt (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (h : Reg w δ x t)
    (hs : s ∈ Icc 0 t) : T s < fl w δ x s := by
  have := h.cc_eq hp hδ hs
  have := cc_pos w T δ s hx
  linarith

theorem Reg.ri_nonneg (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (h : Reg w δ x t)
    (hs : s ∈ Icc 0 t) (hT : 0 < T s) : 0 ≤ ri w T δ x s := by
  have h1 := fl_pos w hδ x s
  exact sub_nonneg.2 (div_le_div_of_nonneg_left zero_le_two (mul_pos h1 hT)
    (mul_le_mul_of_nonneg_left (h.T_lt hp hδ hx hs).le h1.le))

/-- `qq` is nondecreasing. -/
theorem Reg.qq_mono (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (h : Reg w δ x t) {r : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ t) : qq w T δ x r ≤ qq w T δ x s := by
  have hs0 := hr.trans hrs
  rw [hp.qq_int hδ x hr, hp.qq_int hδ x hs0, ← intervalIntegral.integral_add_adjacent_intervals
    (hp.ii_riqq hδ x hr) (((hp.ii_riqq hδ x hs0).symm.trans (hp.ii_riqq hδ x hr)).symm), ← add_assoc]
  refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_ae_restrict hrs ?_)
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  filter_upwards [hp.ae_pos] with u hu hmem
  exact mul_nonneg (h.ri_nonneg hp hδ hx ⟨hr.trans hmem.1, hmem.2.trans hs⟩ (hu (hr.trans hmem.1)))
    (qq_pos _ _ _ _ hx).le

/-- The rate of `log (g'(y)/g'(x))`. -/
def ji (w : ℝ → ℝ) (δ x y u : ℝ) : ℝ :=
  2 / (fl w δ x u * fl w δ x u) - 2 / (fl w δ y u * fl w δ y u)

theorem ii_ji (hw : Continuous w) (hδ : 0 < δ) (x y a b : ℝ) :
    IntervalIntegrable (ji w δ x y) volume a b :=
  ii_of_cont ((cont_inv2 hw hδ x x).sub (cont_inv2 hw hδ y y)) _ _

theorem gp_ratio (hw : Continuous w) (hδ : 0 < δ) (x y s : ℝ) :
    gp w δ y s = gp w δ x s * Real.exp (∫ u in (0 : ℝ)..s, ji w δ x y u) := by
  have : ∫ u in (0 : ℝ)..s, ji w δ x y u = Id w δ x x s - Id w δ y y s :=
    intervalIntegral.integral_sub (ii_of_cont (cont_inv2 hw hδ x x) _ _)
      (ii_of_cont (cont_inv2 hw hδ y y) _ _)
  rw [this, gp, gp, ← Real.exp_add]
  congr 1; ring

/-- Two-point algebra: the rate of the derivative ratio. -/
theorem ji_eq {b A : ℝ} (hb : 0 < b) (hA : 0 < A) :
    2 / (b * b) - 2 / (A * A) = 2 * (A - b) * (A + b) / (b * b * (A * A)) := by
  field_simp; ring

theorem ri_eq {b τ : ℝ} (hb : 0 < b) (hτ : 0 < τ) :
    2 / (b * τ) - 2 / (b * b) = 2 * (b - τ) / (b * b * τ) := by
  field_simp

/-- **Left point controls**: while `(y - x) qq x ≤ 1/4`, `g'(y) ≤ 2 g'(x)`. -/
theorem Reg.grow_left (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (h : Reg w δ x t) (hxy : x < y)
    (hs : s ∈ Icc 0 t) (hq : (y - x) * qq w T δ x s ≤ 1 / 4) : gp w δ y s ≤ 2 * gp w δ x s := by
  have hw := hp.wc
  have hd := sub_pos.2 hxy
  set J : ℝ → ℝ := fun r => ∫ u in (0 : ℝ)..r, ji w δ x y u with hJ
  have hexp := exp_prim hs.1 (f := fun u => -ji w δ x y u) (ii_ji hw hδ x y 0 s).neg
  simp only [intervalIntegral.integral_neg] at hexp
  have hle : ∫ u in (0 : ℝ)..s, 2 * (y - x) * (ri w T δ x u * qq w T δ x u) ≥
      -∫ u in (0 : ℝ)..s, -ji w δ x y u * Real.exp (-J u) := by
    rw [← intervalIntegral.integral_neg]
    have hJc : Continuous J := intervalIntegral.continuous_primitive (ii_ji hw hδ x y) 0
    refine intervalIntegral.integral_mono_ae_restrict hs.1
      ((((ii_ji hw hδ x y 0 s).neg.mul_continuousOn
        (Real.continuous_exp.comp hJc.neg).continuousOn)).neg)
      ((hp.ii_riqq hδ x hs.1).const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [hp.ae_pos] with u hu hmem
    have hut : u ∈ Icc 0 t := ⟨hmem.1, hmem.2.trans hs.2⟩
    have hT := hu hmem.1
    have hb := fl_pos w hδ x u
    have hbA := h.fl_lt hw hδ hxy hut
    have hA := hb.trans hbA
    have hTb := h.T_lt hp hδ hx hut
    have hgx := gp_pos w δ x u
    have hD := (h.dd_eq hw hδ hxy.le hut) ▸ h.dd_le hw hδ hxy hut
    have hrat := gp_ratio hw hδ x y u
    have hE : Real.exp (-J u) = gp w δ x u / gp w δ y u := by
      rw [hrat, Real.exp_neg]; field_simp; rfl
    have hgy := gp_pos w δ y u
    show -(-ji w δ x y u * Real.exp (-J u)) ≤ 2 * (y - x) * (ri w T δ x u * qq w T δ x u)
    rw [hE, ji, ri, qq, ji_eq hb hA, ri_eq hb hT, h.cc_eq hp hδ hut]
    set b := fl w δ x u
    set A := fl w δ y u
    have hc : 0 < b - T u := sub_pos.2 hTb
    have e1 : 2 * (y - x) * (2 * (b - T u) / (b * b * T u) * (gp w δ x u / (b - T u))) =
        4 * (y - x) * gp w δ x u / (b * b * T u) := by field_simp; ring
    rw [e1]
    have e2 : -(-(2 * (A - b) * (A + b) / (b * b * (A * A))) * (gp w δ x u / gp w δ y u)) =
        2 * (A - b) * (A + b) * gp w δ x u / (b * b * (A * A) * gp w δ y u) := by
      field_simp
    rw [e2, div_le_div_iff₀ (by positivity) (by positivity)]
    have hTA : T u ≤ A := (hTb.trans hbA).le
    have k1 : (A - b) * (A + b) * T u ≤ (y - x) * gp w δ y u * (2 * A) * A := by
      have a1 : 0 ≤ A - b := (sub_pos.2 hbA).le
      have a2 : (A - b) * (A + b) ≤ (y - x) * gp w δ y u * (2 * A) :=
        mul_le_mul hD (by linarith) (by positivity) (by positivity)
      exact mul_le_mul a2 hTA hT.le (by positivity)
    have := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 2 * gp w δ x u * (b * b) by positivity)
    nlinarith [this]
  rw [intervalIntegral.integral_const_mul] at hle
  have hQ := hp.qq_int hδ x hs.1
  have hx' : 0 < x⁻¹ := inv_pos.2 hx
  have hE : (1 : ℝ) / 2 ≤ Real.exp (-J s) := by
    have : ∫ u in (0 : ℝ)..s, ri w T δ x u * qq w T δ x u ≤ qq w T δ x s := by linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * (y - x) by linarith)
    show _ ≤ Real.exp (-∫ u in (0 : ℝ)..s, ji w δ x y u)
    rw [hexp]
    linarith
  have hrat := gp_ratio hw hδ x y s
  have hgx := gp_pos w δ x s
  have e3 : Real.exp (J s) * Real.exp (-J s) = 1 := by rw [← Real.exp_add]; simp
  have : Real.exp (J s) ≤ 2 := by
    have := Real.exp_pos (J s)
    nlinarith
  rw [hrat, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left this hgx.le

/-- **Right point controls**: while `(y - x) qq y ≤ 1/8`, `g'(y) ≤ 2 g'(x)`. -/
theorem Reg.grow_right (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (h : Reg w δ x t) (hxy : x < y)
    (hs : s ∈ Icc 0 t) (hq : (y - x) * qq w T δ y s ≤ 1 / 8) : gp w δ y s ≤ 2 * gp w δ x s := by
  have hw := hp.wc
  have hd := sub_pos.2 hxy
  have hy := h.up hw hδ hxy.le
  have hy0 := hx.trans hxy
  have hle : ∫ u in (0 : ℝ)..s, ji w δ x y u ≤
      ∫ u in (0 : ℝ)..s, 4 * (y - x) * (ri w T δ y u * qq w T δ y u) := by
    refine intervalIntegral.integral_mono_ae_restrict hs.1 (ii_ji hw hδ x y 0 s)
      ((hp.ii_riqq hδ y hs.1).const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [hp.ae_pos] with u hu hmem
    have hut : u ∈ Icc 0 t := ⟨hmem.1, hmem.2.trans hs.2⟩
    have hT := hu hmem.1
    have hb := fl_pos w hδ x u
    have hbA := h.fl_lt hw hδ hxy hut
    have hA := hb.trans hbA
    have hTb := h.T_lt hp hδ hx hut
    have hD := (h.dd_eq hw hδ hxy.le hut) ▸ h.dd_le hw hδ hxy hut
    have hgy := gp_pos w δ y u
    have hqu : (y - x) * qq w T δ y u ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_left (hy.qq_mono hp hδ hy0 hmem.1 hmem.2 hs.2) hd.le).trans hq
    show ji w δ x y u ≤ 4 * (y - x) * (ri w T δ y u * qq w T δ y u)
    rw [qq, hy.cc_eq hp hδ hut] at hqu
    rw [ji, ri, qq, ji_eq hb hA, ri_eq hA hT, hy.cc_eq hp hδ hut]
    set b := fl w δ x u
    set A := fl w δ y u
    have hC : 0 < A - T u := sub_pos.2 (hTb.trans hbA)
    have hsm : (y - x) * gp w δ y u ≤ (A - T u) / 8 := by
      rw [← mul_div_assoc, div_le_iff₀ hC] at hqu; linarith
    have hA2 : A ≤ 2 * b := by linarith
    have e1 : 4 * (y - x) * (2 * (A - T u) / (A * A * T u) * (gp w δ y u / (A - T u))) =
        8 * (y - x) * gp w δ y u / (A * A * T u) := by field_simp; ring
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 : (A - b) * (A + b) * T u ≤ (y - x) * gp w δ y u * (2 * (2 * b)) * b := by
      have a1 : 0 ≤ A - b := (sub_pos.2 hbA).le
      have a2 : (A - b) * (A + b) ≤ (y - x) * gp w δ y u * (2 * (2 * b)) :=
        mul_le_mul hD (by linarith) (by positivity) (by positivity)
      exact mul_le_mul a2 hTb.le hT.le (by positivity)
    have := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 2 * (A * A) by positivity)
    nlinarith [this]
  rw [intervalIntegral.integral_const_mul] at hle
  have hQ := hp.qq_int hδ y hs.1
  have hx' : 0 < y⁻¹ := inv_pos.2 hy0
  have hE : ∫ u in (0 : ℝ)..s, ji w δ x y u ≤ 1 / 2 := by
    have : ∫ u in (0 : ℝ)..s, ri w T δ y u * qq w T δ y u ≤ qq w T δ y s := by linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * (y - x) by linarith)
    linarith
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have h1 := Real.exp_one_lt_three
    have h3 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  rw [gp_ratio hw hδ x y s, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 hE).trans h2) (gp_pos _ _ _ _).le

end

end IGBlueprint.Lib.ExtMillerWu
