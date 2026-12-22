import IGBlueprint.Lib.N24_1FinSrc
import IGBlueprint.Lib.N21_1DiskLogFlow
import IGBlueprint.Lib.RadWin
import IGBlueprint.Lib.RadialChordal

/-!
# Node 24.1: the radial logarithms and the chordal logarithms along a window

On a window of the radial driver, `y_t` is the radial image of `ζ`, `θ_t` the pole, and the
chordal image of the chart point is `Φ_t`. With `h = y e^{-iθ}`:

* `logDeriv_window`: `Im log f_t' = Im log g_t' - (θ_t + 2 arg(1 - h_t)) + (θ_0 + 2 arg(1 - h_0))`;
* `poleInt_window`: the profile of the pole changes by
  `σ (Im log(y_t/ζ) - (θ_t - θ_0) - 2 (arg(1 - h_t) - arg(1 - h_0))) + b Re log(y_t/ζ)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open QuantumZipper (fwdMap fwdHull)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.N21_1Pair

/-! ### Algebra -/

theorem cis_two_mul_half {Y Z : ℝ} (hs : Real.sin (Y / 2) ≠ 0) (hZ : Z = Real.cot (Y / 2)) :
    (Z : ℂ) - Complex.I ≠ 0 ∧ cis Y * (Z - Complex.I) = Z + Complex.I := by
  have hne : (Z : ℂ) - Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
  refine ⟨hne, ?_⟩
  have hs' : (Real.sin (Y / 2) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hc : cis Y = (Real.cos (Y / 2) + Real.sin (Y / 2) * Complex.I) ^ 2 := by
    unfold cis
    rw [show (Y : ℂ) * Complex.I = ((Y / 2 : ℝ) : ℂ) * Complex.I + ((Y / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    ring
  have h1 : (Real.sin (Y / 2) : ℂ) ^ 2 + (Real.cos (Y / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (Y / 2)
  rw [hc, hZ, Real.cot_eq_cos_div_sin]
  push_cast
  push_cast at h1 hs'
  field_simp
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (Complex.cos (Y / 2) + Complex.sin (Y / 2) * Complex.I) * h1 +
    (Complex.cos (Y / 2) + Complex.sin (Y / 2) * Complex.I) * (-(Complex.sin (Y / 2)) ^ 2) * hI

/-- The Schwarz kernel through the chordal image. -/
theorem radQ_eq {A Z : ℝ} {h c Φ : ℂ} (hA : A ≠ 0) (hh : 1 - h ≠ 0)
    (hZ : (Z : ℂ) - Complex.I ≠ 0) (hc : c * (Z - Complex.I) = Z + Complex.I) (hη : 1 - h * c ≠ 0)
    (hΦ : Φ * (1 - h) = A * (Complex.I * (1 + h) - Z * (1 - h))) :
    Φ ≠ 0 ∧ radQ (h * c) = Complex.I * (A * (1 + Z ^ 2) / Φ + Z) := by
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA
  have hc' : c = (Z + Complex.I) / (Z - Complex.I) := by rw [eq_div_iff hZ, hc]
  set Q : ℂ := (Z - Complex.I) - h * (Z + Complex.I) with hQ
  have hQe : 1 - h * c = Q / (Z - Complex.I) := by rw [hc', hQ]; field_simp
  have hQ0 : Q ≠ 0 := fun h0 => hη (by rw [hQe, h0, zero_div])
  have hΦe : Φ = -(A * Q) / (1 - h) := by
    rw [eq_div_iff hh, hΦ, hQ]; ring
  have hΦ0 : Φ ≠ 0 := by
    rw [hΦe]
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero hA' hQ0)) hh
  refine ⟨hΦ0, ?_⟩
  have hnum : 1 + h * c = ((Z - Complex.I) + h * (Z + Complex.I)) / (Z - Complex.I) := by
    rw [hc']; field_simp
  rw [radQ, hnum, hQe, div_div_div_cancel_right₀ hZ, hΦe]
  rw [div_eq_iff hQ0]
  have h1 : (A : ℂ) * (1 + Z ^ 2) / (-(A * Q) / (1 - h)) = -((1 + Z ^ 2) * (1 - h)) / Q := by
    field_simp
  rw [h1, hQ]
  have hQ0' : (Z : ℂ) - Complex.I - h * (Z + Complex.I) ≠ 0 := hQ0
  field_simp
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination ((Z : ℂ) + Z * h) * hI

/-- The first identity between the kernels. -/
theorem kernel_rel {A Z : ℝ} {h Φ K : ℂ} (hA : A ≠ 0) (hh : 1 - h ≠ 0) (hΦ0 : Φ ≠ 0)
    (hΦ : Φ * (1 - h) = A * (Complex.I * (1 + h) - Z * (1 - h)))
    (hK : K = A * (1 + Z ^ 2) / Φ) :
    Complex.I * K * (1 + h) / (1 - h) = 1 + Z ^ 2 + K * Z := by
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA
  have h1 : Complex.I * (1 + h) / (1 - h) = Φ / A + Z := by
    rw [div_eq_iff hh]
    have : Φ / A * (1 - h) = Complex.I * (1 + h) - Z * (1 - h) := by
      rw [div_mul_eq_mul_div, hΦ, mul_div_cancel_left₀ _ hA']
    linear_combination -this
  have h2 : Complex.I * K * (1 + h) / (1 - h) = K * (Complex.I * (1 + h) / (1 - h)) := by ring
  rw [h2, h1, hK]
  field_simp

/-- The derivative of the chordal logarithm. -/
theorem logDeriv_rel {Z : ℝ} {h K ρ : ℂ} (hρ : ρ = Complex.I * (K + Z))
    (hr : Complex.I * K * (1 + h) / (1 - h) = 1 + Z ^ 2 + K * Z) (hh : 1 - h ≠ 0) :
    -(K ^ 2) / 2 = ((ρ + 1) ^ 2 / 2 - 1) - (Z ^ 2 + 1) / 2 - Complex.I * Z
      - 2 * (-(h * (Complex.I * K)) / (1 - h)) := by
  have h1 : Complex.I * K * (1 + h) / (1 - h) =
      Complex.I * K + 2 * (h * (Complex.I * K)) / (1 - h) := by field_simp; ring
  rw [h1] at hr
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [hρ]
  have h2 : 2 * (-(h * (Complex.I * K)) / (1 - h)) =
      -(2 * (h * (Complex.I * K)) / (1 - h)) := by ring
  rw [h2]
  linear_combination -hr - (K + Z) ^ 2 / 2 * hI

/-- The derivative of the profile. -/
theorem pole_rel {Z : ℝ} {h K ρ : ℂ} (σ b : ℝ) (hρ : ρ = Complex.I * (K + Z))
    (hr : Complex.I * K * (1 + h) / (1 - h) = 1 + Z ^ 2 + K * Z) (hh : 1 - h ≠ 0) :
    K.im * (σ * Z - b) = σ * (ρ.im - Z - 2 * (-(h * (Complex.I * K)) / (1 - h)).im) + b * ρ.re := by
  have h1 : Complex.I * K * (1 + h) / (1 - h) =
      Complex.I * K + 2 * (h * (Complex.I * K)) / (1 - h) := by field_simp; ring
  rw [h1] at hr
  have h2 := congrArg Complex.im hr
  have h3 : (2 * (h * (Complex.I * K)) / (1 - h)).im =
      -(2 * (-(h * (Complex.I * K)) / (1 - h)).im) := by
    have : (2 * (h * (Complex.I * K)) / (1 - h)) =
        ((-2 : ℝ) : ℂ) * (-(h * (Complex.I * K)) / (1 - h)) := by push_cast; ring
    rw [this, Complex.im_ofReal_mul]; ring
  rw [Complex.add_im, h3] at h2
  have h4 : (Complex.I * K).im = K.re := by simp
  have h5 : ((1 : ℂ) + Z ^ 2 + K * Z).im = K.im * Z := by
    have : ((1 : ℂ) + Z ^ 2 + K * Z) = ((1 + Z ^ 2 : ℝ) : ℂ) + K * Z := by push_cast; ring
    rw [this, Complex.add_im, Complex.ofReal_im, Complex.im_mul_ofReal, zero_add]
  rw [h4, h5] at h2
  have h6 : ρ.im = K.re + Z := by rw [hρ]; simp
  have h7 : ρ.re = -K.im := by rw [hρ]; simp
  rw [h6, h7]
  linear_combination -σ * h2

end IGBlueprint.Lib.N24_1Fin
