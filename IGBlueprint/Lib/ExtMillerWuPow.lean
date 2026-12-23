import IGBlueprint.Lib.ExtMillerWuSuper
import IGBlueprint.Lib.ExtMillerWuDrift

/-!
# Miller–Wu, boundary dimension: four supermartingales
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

instance : Add Ex := ⟨fun e f => ⟨e.a₁ + f.a₁, e.a₂ + f.a₂, e.p + f.p, e.q + f.q, e.e₁ + f.e₁,
  e.e₂ + f.e₂, e.e₃ + f.e₃⟩⟩

theorem Ex.add_def (e f : Ex) : e + f = ⟨e.a₁ + f.a₁, e.a₂ + f.a₂, e.p + f.p, e.q + f.q,
  e.e₁ + f.e₁, e.e₂ + f.e₂, e.e₃ + f.e₃⟩ := rfl

/-- The one-point exponent. -/
def al (κ ρ : ℝ) : ℝ := (ρ + 2) * (ρ + 4 - κ / 2) / κ

/-- The angular exponent. -/
def be (κ ρ : ℝ) : ℝ := 2 * (ρ + 4 - κ / 2) / κ

/-- The one-point martingale at the left point. -/
def mX (κ ρ : ℝ) : Ex := ⟨al κ ρ, 0, -be κ ρ, be κ ρ - al κ ρ, 0, 0, 0⟩

/-- The one-point martingale at the right point. -/
def mY (κ ρ : ℝ) : Ex := ⟨0, al κ ρ, 0, 0, -be κ ρ, be κ ρ - al κ ρ, 0⟩

theorem KK_X {κ ρ a p q e₃ τ b A : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) (hb : 0 < b) (hA : 0 < A) :
    KK κ ρ (mX κ ρ + ⟨a, 0, p, q, 0, 0, e₃⟩) τ b A = (b ^ 2)⁻¹ * (-2 * a - 2 * q
      - p * ((ρ + 4 - κ / 2) + 2) + κ * p ^ 2 / 2 + (ρ * p - 2 * q) * ((b - τ) / τ)
      - 2 * e₃ * (b / A)) := by
  simp only [KK, mX, Ex.add_def, al, be]
  field_simp
  ring

theorem KK_Y {κ ρ a f p q e₃ τ b A : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) (hb : 0 < b) (hA : 0 < A) :
    KK κ ρ (mY κ ρ + ⟨0, a, p, q, 0, f, e₃⟩) τ b A = (b ^ 2)⁻¹ * (-2 * a * (b / A) ^ 2
      - 2 * f * (b / A) * (1 + (b - τ) / τ) + p * ((ρ + 4 - κ / 2) - 2) - 2 * q + κ * p ^ 2 / 2
      + (ρ * p - 2 * q) * ((b - τ) / τ) - 2 * (ρ + 4 - κ / 2) * p * (b / A)
      - 2 * e₃ * (b / A)) := by
  simp only [KK, mY, Ex.add_def, al, be]
  field_simp
  ring

section det

variable {w T V : ℝ → ℝ} {δ x y t s : ℝ}

theorem Pth.UU_add (hp : Pth w T V) (hδ : 0 < δ) (e f : Ex) (x y : ℝ) (hs : 0 ≤ s) :
    UU (e + f) w T δ x y s = UU e w T δ x y s * UU f w T δ x y s := by
  have h1 : ∫ u in (0 : ℝ)..s, lamL (e + f) w T δ x y u =
      (∫ u in (0 : ℝ)..s, lamL e w T δ x y u) + ∫ u in (0 : ℝ)..s, lamL f w T δ x y u := by
    rw [← intervalIntegral.integral_add (hp.ii_lamL hδ e x y hs) (hp.ii_lamL hδ f x y hs)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [lamL, Ex.add_def]; ring
  rw [UU, UU, UU, ← Real.exp_add, h1]
  congr 1
  simp only [ell0, Ex.add_def]; ring

/-- A power of `b/(g - V)`. -/
theorem Reg.UU_psi (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (hxy : x < y) (hs : 0 ≤ s) (p : ℝ) :
    UU ⟨0, 0, p, -p, 0, 0, 0⟩ w T δ x y s = (cc w T δ x s / fl w δ x s) ^ (-p) := by
  have h1 := cc_pos w T δ s hx
  have h2 := fl_pos w hδ x s
  rw [hp.UU_eq hδ _ hx hxy hs, Real.div_rpow h1.le h2.le, Real.rpow_neg h2.le]
  simp only [Real.rpow_zero, one_mul, mul_one]
  field_simp

theorem Reg.UU_bD (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (hxy : x < y) (hs : 0 ≤ s) (q : ℝ) :
    UU ⟨0, 0, q, 0, 0, 0, -q⟩ w T δ x y s = (fl w δ x s / dd w δ x y s) ^ q := by
  have h1 := dd_pos w δ s hxy
  have h2 := fl_pos w hδ x s
  rw [hp.UU_eq hδ _ hx hxy hs, Real.div_rpow h2.le h1.le, Real.rpow_neg h1.le]
  simp only [Real.rpow_zero, one_mul, mul_one]
  rw [div_eq_mul_inv]

theorem Pth.UU_D (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (hxy : x < y) (hs : 0 ≤ s) (q : ℝ) :
    UU ⟨0, 0, 0, 0, 0, 0, q⟩ w T δ x y s = dd w δ x y s ^ q := by
  rw [hp.UU_eq hδ _ hx hxy hs]
  simp only [Real.rpow_zero, one_mul]

theorem Pth.UU_Q (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (hxy : x < y) (hs : 0 ≤ s) (a : ℝ) :
    UU ⟨a, 0, 0, -a, 0, 0, 0⟩ w T δ x y s = qq w T δ x s ^ a := by
  have h1 := cc_pos w T δ s hx
  rw [hp.UU_eq hδ _ hx hxy hs, qq, Real.div_rpow (gp_pos _ _ _ _).le h1.le, Real.rpow_neg h1.le]
  simp only [Real.rpow_zero, mul_one]
  rw [div_eq_mul_inv]

theorem Pth.UU_Qy (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (hxy : x < y) (hs : 0 ≤ s) (a : ℝ) :
    UU ⟨0, a, 0, 0, 0, -a, 0⟩ w T δ x y s = qq w T δ y s ^ a := by
  have h1 := cc_pos w T δ s (hx.trans hxy)
  rw [hp.UU_eq hδ _ hx hxy hs, qq, Real.div_rpow (gp_pos _ _ _ _).le h1.le, Real.rpow_neg h1.le]
  simp only [Real.rpow_zero, one_mul, mul_one]
  rw [div_eq_mul_inv]

/-- The state of a regular pair at a time with `T > 0`. -/
theorem Reg.state (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (hxy : x < y) (h : Reg w δ x t)
    (hs : s ∈ Icc 0 t) (hT : 0 < T s) :
    T s < fl w δ x s ∧ fl w δ x s < fl w δ y s ∧
      cc w T δ x s / fl w δ x s = (fl w δ x s - T s) / T s / (1 + (fl w δ x s - T s) / T s) ∧
      fl w δ x s / fl w δ y s ≤ 1 ∧ 0 ≤ fl w δ x s / fl w δ y s ∧
      0 < (fl w δ x s - T s) / T s := by
  have h1 := h.T_lt hp hδ hx hs
  have h2 := h.fl_lt hp.wc hδ hxy hs
  have h3 := fl_pos w hδ x s
  refine ⟨h1, h2, ?_, ?_, ?_, div_pos (sub_pos.2 h1) hT⟩
  · have e : 1 + (fl w δ x s - T s) / T s = fl w δ x s / T s := by
      rw [sub_div, div_self hT.ne']; ring
    rw [h.cc_eq hp hδ hs, e, div_div_div_cancel_right₀ hT.ne']
  · rw [div_le_one (h3.trans h2)]; exact h2.le
  · exact div_nonneg h3.le (h3.trans h2).le

theorem Reg.phi_le_bD (hw : Continuous w) (hδ : 0 < δ) (hxy : x < y) (h : Reg w δ x t)
    (hs : s ∈ Icc 0 t) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    fl w δ x s / fl w δ y s ≤ (fl w δ x s / dd w δ x y s) ^ q := by
  have h2 := h.fl_lt hw hδ hxy hs
  have h3 := fl_pos w hδ x s
  have h4 := dd_pos w δ s hxy
  have h5 := h.dd_eq hw hδ hxy.le hs
  have h6 : 0 < fl w δ x s / fl w δ y s := div_pos h3 (h3.trans h2)
  calc fl w δ x s / fl w δ y s = (fl w δ x s / fl w δ y s) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (fl w δ x s / fl w δ y s) ^ q :=
      Real.rpow_le_rpow_of_exponent_ge h6 ((div_le_one (h3.trans h2)).2 h2.le) hq1
    _ ≤ _ := Real.rpow_le_rpow h6.le (div_le_div_of_nonneg_left h3.le h4 (by linarith)) hq.le

end det

end IGBlueprint.Lib.ExtMillerWu
