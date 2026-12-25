import MoT.S07HA
import MoT.SrfBase

/-!
# S07H, file E: the drift identities of Lemma 7.2 (algebra)

`x = g/U`, `v = V/U`, `𝒫(v) = i c`. `drift_obs`: the drifts of the four logarithms and the Itô term cancel, up to the constant
`(1 - r/2)/γ`. `drift_cov`: the derivative of the kernel is `-Im 𝒫(x) Im 𝒫(y)`, where `Im 𝒫(x) = JJ x`.
-/

set_option autoImplicit false
noncomputable section

open IGBlueprint
open scoped Real

namespace MoT.S07H

/-- `Im 𝒫(x) = 2 Im (x/(1-x))`. -/
def JJ (x : ℂ) : ℝ := 2 * (x / (1 - x)).im

theorem drift_complex {g r : ℂ} {x v p : ℂ} (hg : g ≠ 0) (hx : 1 - x ≠ 0) (hv : v ≠ 0) (hv1 : 1 - v ≠ 0) (hxv : v - x ≠ 0)
    (hp : (1 + v) / (1 - v) = p) :
    2 / g * (-(x * (-EE x 0 + r / 2 * p)) / (1 - x)) - r / g * (-(x / v * (-EE x 0 + p)) / (1 - x / v)) -
      (2 / g + g / 2 - (r - 2) / (2 * g)) * (-EE x 0) + (2 / g + g / 2) * (-EE x x) - (1 - r / 2) / g +
      1 / 2 * (2 / g * (g ^ 2 * x / (1 - x) ^ 2)) = 0 := by
  have h1 : 1 - x / v = (v - x) / v := by field_simp
  rw [← hp, h1]
  unfold EE
  field_simp
  ring

theorem drift_obs {γ r c : ℝ} (hγ : γ ≠ 0) {x v : ℂ} (hx : ‖x‖ < 1) (hv : ‖v‖ = 1) (hv1 : v ≠ 1) (hc : radQ v = Complex.I * c) :
    2 / γ * (-(x * (-EE x 0 - ((-(r / 2 * c) : ℝ) : ℂ) * Complex.I)) / (1 - x)).re -
      r / γ * (-(x / v * (-EE x 0 - ((-c : ℝ) : ℂ) * Complex.I)) / (1 - x / v)).re -
      (Q γ - (r - 2) / (2 * γ)) * (-EE x 0).re + Q γ * (-EE x x).re - (1 - r / 2) / γ * 1 +
      1 / 2 * (2 / γ * ((γ : ℂ) ^ 2 * x / (1 - x) ^ 2).re) = 0 := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hxv : v - x ≠ 0 := by
    intro h; rw [sub_eq_zero.1 h] at hv; linarith
  have h := drift_complex (g := (γ : ℂ)) (r := (r : ℂ)) (x := x) (p := Complex.I * c) (Complex.ofReal_ne_zero.2 hγ) (one_sub_ne hx) hv0
    (sub_ne_zero.2 hv1.symm) hxv hc
  have h2 := congrArg Complex.re h
  have e1 : (-EE x 0 - ((-(r / 2 * c) : ℝ) : ℂ) * Complex.I) = -EE x 0 + r / 2 * (Complex.I * c) := by push_cast; ring
  have e2 : (-EE x 0 - ((-c : ℝ) : ℂ) * Complex.I) = -EE x 0 + Complex.I * c := by push_cast; ring
  rw [e1, e2]
  have m (a : ℝ) (y : ℂ) : a * y.re = ((a : ℂ) * y).re := (Complex.re_ofReal_mul a y).symm
  rw [show (1 - r / 2) / γ * 1 = (((1 - r / 2) / γ : ℝ) : ℂ).re by simp]
  simp only [m, ← Complex.sub_re, ← Complex.add_re]
  rw [Complex.zero_re] at h2
  rw [← h2]
  congr 1
  simp only [Q, QuantumZipper.Qc]
  push_cast
  ring

theorem drift_cov {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    -(-EE x y).re - (-(x * star y * (-EE x 0 + star (-EE y 0))) / (1 - x * star y)).re + (-EE x 0).re + (-EE y 0).re + 1 =
      -(JJ x * JJ y) := by
  have h1 := one_sub_ne hx
  have h2 := one_sub_ne hy
  have h3 : 1 - star y ≠ 0 := one_sub_ne (by rwa [norm_star])
  have h4 : 1 - x * star y ≠ 0 := one_sub_ne (by
    rw [norm_mul, norm_star]; nlinarith [norm_nonneg x, norm_nonneg y])
  let a := 1 / (1 - x)
  let b := 1 / (1 - y)
  have hb : star b = 1 / (1 - star y) := by simp [b]
  have e1 : EE x y = 2 * (a * b) - 1 := by simp only [EE, a, b]; field_simp
  have e2 : EE x 0 = 2 * a - 1 := by simp only [EE, a]; field_simp; ring
  have e3 : EE y 0 = 2 * b - 1 := by simp only [EE, b]; field_simp; ring
  have e4 : -(x * star y * (-EE x 0 + star (-EE y 0))) / (1 - x * star y) = 2 * ((a - 1) * (star b - 1)) := by
    rw [e2, e3]
    simp only [star_neg, star_sub, star_mul', star_one, hb, a]
    have : star (2 : ℂ) = 2 := by simp
    rw [this]
    field_simp
    ring
  have e5 : JJ x = 2 * a.im := by
    have : x / (1 - x) = a - 1 := by simp only [a]; field_simp; ring
    rw [JJ, this]; simp
  have e6 : JJ y = 2 * b.im := by
    have : y / (1 - y) = b - 1 := by simp only [b]; field_simp; ring
    rw [JJ, this]; simp
  rw [e4, e1, e2, e3, e5, e6]
  have s1 : (star b).re = b.re := rfl
  have s2 : (star b).im = -b.im := rfl
  simp only [Complex.neg_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.re_ofNat, Complex.im_ofNat, s1, s2]
  ring

theorem noise_obs {γ : ℝ} (hγ : γ ≠ 0) (x : ℂ) : 2 / γ * (-(x * (-(γ * Complex.I))) / (1 - x)).re = -JJ x := by
  have e : -(x * (-(γ * Complex.I))) / (1 - x) = (γ : ℂ) * (Complex.I * (x / (1 - x))) := by ring
  rw [e, Complex.re_ofReal_mul, Complex.I_mul_re, JJ]
  field_simp

theorem abs_JJ_le {x : ℂ} {ρ : ℝ} (hρ : ρ < 1) (hx : ‖x‖ ≤ ρ) : |JJ x| ≤ 2 / (1 - ρ) := by
  have h0 : 0 < 1 - ρ := by linarith
  rw [JJ, abs_mul, abs_two]
  have h1 : |(x / (1 - x)).im| ≤ 1 / (1 - ρ) := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_div]
    exact div_le_div₀ zero_le_one (hx.trans hρ.le) h0 (one_sub_bound hx)
  calc 2 * |(x / (1 - x)).im| ≤ 2 * (1 / (1 - ρ)) := by gcongr
    _ = 2 / (1 - ρ) := by ring

end MoT.S07H
