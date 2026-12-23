import IGBlueprint.Lib.SchrammWilson
import IGBlueprint.DiskMean

/-!
# Node 24.1: angles of the chart

`arg_mob_pos`, `arg_mob_neg`: the argument of `mob y - x_v`, where `x_v` is the chart point of the
boundary point `e^{iv}`, is `arg(1 - y e^{-iv}) - arg(1 - y e^{-iθ})` plus an explicit angle.
`harmonic_chart`: the angular mean of a circular word is the angular mean of the word of the chart
points minus the angle of the pole.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW

/-- The angle of `1 - y e^{-iφ}`. -/
def ang (φ : ℝ) (y : ℂ) : ℝ := (1 - y * cis (-φ)).arg

theorem abs_ang_lt {φ : ℝ} {y : ℂ} (hy : ‖y‖ < 1) : |ang φ y| < Real.pi / 2 := by
  rw [ang, Complex.abs_arg_lt_pi_div_two_iff]
  left
  have h : ‖y * cis (-φ)‖ < 1 := by rwa [norm_mul, norm_cis, mul_one]
  have := (Complex.re_le_norm (y * cis (-φ))).trans_lt h
  simp only [Complex.sub_re, Complex.one_re]
  linarith

theorem one_sub_mul_ne {φ : ℝ} {y : ℂ} (hy : ‖y‖ < 1) : 1 - y * cis (-φ) ≠ 0 := fun h => by
  have h' : ‖y * cis (-φ)‖ < 1 := by rwa [norm_mul, norm_cis, mul_one]
  rw [← sub_eq_zero.1 h, norm_one] at h'
  exact lt_irrefl _ h'

theorem cis_add' (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_sub_cis (θ v : ℝ) :
    cis θ - cis v = cis ((θ + v) / 2) * (2 * Complex.I * Real.sin ((θ - v) / 2)) := by
  have h1 : cis θ = cis ((θ + v) / 2) * cis ((θ - v) / 2) := by rw [← cis_add']; congr 1; ring
  have h2 : cis v = cis ((θ + v) / 2) * cis (-((θ - v) / 2)) := by rw [← cis_add']; congr 1; ring
  have h3 : cis ((θ - v) / 2) - cis (-((θ - v) / 2)) = 2 * Complex.I * Real.sin ((θ - v) / 2) := by
    unfold cis
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h1, h2, ← h3]; ring

/-- The chart difference in polar form. -/
theorem mob_polar {A C θ v : ℝ} (hs : Real.sin ((θ - v) / 2) ≠ 0) {y : ℂ} (hy : ‖y‖ < 1) :
    mob A C (cis θ) y - ((A * Real.cot ((θ - v) / 2) + C : ℝ) : ℂ) =
      ((A / Real.sin ((θ - v) / 2) : ℝ) : ℂ) * cis (Real.pi - (θ - v) / 2) *
        ((1 - y * cis (-v)) / (1 - y * cis (-θ))) := by
  have hpy : cis θ - y ≠ 0 := fun h => by
    have : ‖y‖ = 1 := by rw [← sub_eq_zero.1 h, norm_cis]
    exact hy.ne this
  have hpv : cis θ - cis v ≠ 0 := cis_sub_ne hs
  have h1 : (((A * Real.cot ((θ - v) / 2) + C : ℝ) : ℂ)) = mob A C (cis θ) (cis v) := by
    rw [mob_eq, cay_cis hs]; push_cast; ring
  rw [h1, mob_sub A C _ _ _ hpy hpv, cis_sub_cis]
  have hsC : (Real.sin ((θ - v) / 2) : ℂ) ≠ 0 := by exact_mod_cast hs
  have h2 : cis (Real.pi - (θ - v) / 2) = -(cis v / cis ((θ + v) / 2)) := by
    rw [div_eq_mul_inv (cis v), ← cis_neg, ← cis_add']
    unfold cis
    have : ((Real.pi - (θ - v) / 2 : ℝ) : ℂ) * Complex.I =
        Real.pi * Complex.I + ((v + -((θ + v) / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have h3 : 1 - y * cis (-θ) = (cis θ - y) / cis θ := by
    rw [cis_neg]; have := cis_ne_zero θ; field_simp
  have h4 : 1 - y * cis (-v) = -(y - cis v) / cis v := by
    rw [cis_neg]; have := cis_ne_zero v; field_simp; ring
  rw [h2, h3, h4]
  have c1 := cis_ne_zero θ
  have c2 := cis_ne_zero v
  have c3 := cis_ne_zero ((θ + v) / 2)
  have hI := Complex.I_ne_zero
  push_cast
  push_cast at hsC
  field_simp

theorem arg_mob_pos {A C θ v : ℝ} (hA : 0 < A) (hg : θ - v ∈ Ioo 0 (2 * Real.pi)) {y : ℂ}
    (hy : ‖y‖ < 1) :
    (mob A C (cis θ) y - ((A * Real.cot ((θ - v) / 2) + C : ℝ) : ℂ)).arg =
      ang v y - ang θ y + Real.pi - (θ - v) / 2 := by
  have hsp : 0 < Real.sin ((θ - v) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hg.1]) (by linarith [hg.2])
  have hpol := mob_polar (A := A) (C := C) hsp.ne' hy
  have h1 := one_sub_mul_ne (φ := v) hy
  have h2 := one_sub_mul_ne (φ := θ) hy
  set u₁ := 1 - y * cis (-v) with hu1
  set u₂ := 1 - y * cis (-θ) with hu2
  set S : ℝ := ang v y - ang θ y + Real.pi - (θ - v) / 2 with hS
  set R : ℝ := A / Real.sin ((θ - v) / 2) * (‖u₁‖ / ‖u₂‖) with hR
  have hR0 : 0 < R := mul_pos (div_pos hA hsp) (div_pos (norm_pos_iff.2 h1) (norm_pos_iff.2 h2))
  have e : mob A C (cis θ) y - ((A * Real.cot ((θ - v) / 2) + C : ℝ) : ℂ) =
      (R : ℂ) * (Complex.cos S + Complex.sin S * Complex.I) := by
    rw [hpol, ← Complex.exp_mul_I]
    have e1 : u₁ = ‖u₁‖ * Complex.exp (ang v y * Complex.I) := (Complex.norm_mul_exp_arg_mul_I u₁).symm
    have e2 : u₂ = ‖u₂‖ * Complex.exp (ang θ y * Complex.I) := (Complex.norm_mul_exp_arg_mul_I u₂).symm
    have n2 : (‖u₂‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h2
    have e3 : u₁ / u₂ = (‖u₁‖ / ‖u₂‖ : ℂ) * Complex.exp ((ang v y - ang θ y) * Complex.I) := by
      rw [sub_mul, Complex.exp_sub]
      conv_lhs => rw [e1, e2]
      have := Complex.exp_ne_zero (ang θ y * Complex.I)
      field_simp
    have e4 : (S : ℂ) * Complex.I =
        ((Real.pi - (θ - v) / 2 : ℝ) : ℂ) * Complex.I + (ang v y - ang θ y) * Complex.I := by
      rw [hS]; push_cast; ring
    rw [e3, e4, Complex.exp_add, hR]
    unfold cis
    push_cast
    ring
  have him : 0 < (mob A C (cis θ) y - ((A * Real.cot ((θ - v) / 2) + C : ℝ) : ℂ)).im := by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact im_mob_pos hA (norm_cis θ) (by simpa using hy)
  have hsin : 0 < Real.sin S := by
    rw [e, Complex.im_ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at him
    exact (mul_pos_iff_of_pos_left hR0).1 him
  have a1 := abs_lt.1 (abs_ang_lt (φ := v) hy)
  have a2 := abs_lt.1 (abs_ang_lt (φ := θ) hy)
  have hS1 : -Real.pi < S := by rw [hS]; linarith [hg.2]
  have hS2 : S < 2 * Real.pi := by rw [hS]; linarith [hg.1]
  have hSI : S ∈ Ioc (-Real.pi) Real.pi := by
    refine ⟨hS1, le_of_not_gt fun h => ?_⟩
    have : Real.sin (S - Real.pi) ≥ 0 :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith
  rw [e]
  exact Complex.arg_mul_cos_add_sin_mul_I hR0 hSI

theorem arg_mob_neg {A C θ v : ℝ} (hA : 0 < A) (hg : θ - v ∈ Ioo (-(2 * Real.pi)) 0) {y : ℂ}
    (hy : ‖y‖ < 1) :
    (mob A C (cis θ) y - ((A * Real.cot ((θ - v) / 2) + C : ℝ) : ℂ)).arg =
      ang v y - ang θ y - (θ - v) / 2 := by
  have h := arg_mob_pos (A := A) (C := C) (θ := θ) (v := v - 2 * Real.pi) hA
    ⟨by linarith [hg.1], by linarith [hg.2]⟩ hy
  have e1 : Real.cot ((θ - (v - 2 * Real.pi)) / 2) = Real.cot ((θ - v) / 2) := by
    rw [show (θ - (v - 2 * Real.pi)) / 2 = (θ - v) / 2 + Real.pi by ring, Real.cot_eq_cos_div_sin,
      Real.cot_eq_cos_div_sin, Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]
  have e2 : ang (v - 2 * Real.pi) y = ang v y := by
    unfold ang cis
    congr 3
    have : ((-(v - 2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        ((-v : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [e1, e2] at h
  rw [h]; ring

/-! ### The angular mean -/

section Mean

variable {ι : Type*} [Fintype ι]

/-- The angular mean with free data. -/
def cHarm (q C w : ℝ) (v ρ : ι → ℝ) (z : ℂ) : ℝ :=
  C - (w + (∑ i, ρ i * v i) / 2) / Real.sqrt q - 2 / Real.sqrt q * ang w z -
    ∑ i, ρ i / Real.sqrt q * ang (v i) z

/-- The angular mean of the marks `x` relative to the driver, `R i` for the right side. -/
def lHarm (q : ℝ) (ρ : ι → ℝ) (R : ι → Prop) [DecidablePred R] (x : ι → ℝ) (Φ : ℂ) : ℝ :=
  1 / Real.sqrt q * (Real.pi * (1 + ∑ i, if R i then ρ i else 0) - 2 * Φ.arg -
    ∑ i, ρ i * (Φ - x i).arg)

/-- **The angular mean in the chart.** `o i` is the turn of the mark `i`. -/
theorem harmonic_chart (q K : ℝ) {A C θ w : ℝ} {v ρ o : ι → ℝ} {R : ι → Prop} [DecidablePred R]
    (hA : 0 < A) (hY : θ - w ∈ Ioo 0 (2 * Real.pi))
    (ho : ∀ i y, ang (v i + o i) y = ang (v i) y)
    (hR : ∀ i, R i → θ - (v i + o i) ∈ Ioo 0 (2 * Real.pi))
    (hL : ∀ i, ¬R i → θ - (v i + o i) ∈ Ioo (-(2 * Real.pi)) 0) {y : ℂ} (hy : ‖y‖ < 1) :
    cHarm q K w v ρ y =
      lHarm q ρ R (fun i => A * Real.cot ((θ - (v i + o i)) / 2) - A * Real.cot ((θ - w) / 2))
        (mob A C (cis θ) y - ((A * Real.cot ((θ - w) / 2) + C : ℝ) : ℂ)) -
      (2 + ∑ i, ρ i) / (2 * Real.sqrt q) * (θ + 2 * ang θ y) +
      (K + (Real.pi + (∑ i, ρ i * o i) / 2) / Real.sqrt q) := by
  have h1 := arg_mob_pos (C := C) hA hY hy
  have h2 : ∀ i, (mob A C (cis θ) y - ((A * Real.cot ((θ - w) / 2) + C : ℝ) : ℂ) -
      ((A * Real.cot ((θ - (v i + o i)) / 2) - A * Real.cot ((θ - w) / 2) : ℝ) : ℂ)).arg =
      ang (v i) y - ang θ y + (if R i then Real.pi else 0) - (θ - (v i + o i)) / 2 := by
    intro i
    have e : (mob A C (cis θ) y - ((A * Real.cot ((θ - w) / 2) + C : ℝ) : ℂ) -
        ((A * Real.cot ((θ - (v i + o i)) / 2) - A * Real.cot ((θ - w) / 2) : ℝ) : ℂ)) =
        mob A C (cis θ) y - ((A * Real.cot ((θ - (v i + o i)) / 2) + C : ℝ) : ℂ) := by
      push_cast; ring
    rw [e]
    by_cases h : R i
    · rw [ite_eq_left h, arg_mob_pos hA (hR i h) hy, ho]
    · rw [ite_eq_right h, arg_mob_neg hA (hL i h) hy, ho]; ring
  unfold lHarm cHarm
  simp only [h1, h2]
  have h3 : ∑ i, ρ i * (ang (v i) y - ang θ y + (if R i then Real.pi else 0) -
      (θ - (v i + o i)) / 2) = (∑ i, ρ i * ang (v i) y) + Real.pi * (∑ i, if R i then ρ i else 0) +
      (∑ i, ρ i * v i) / 2 + (∑ i, ρ i * o i) / 2 - (∑ i, ρ i) * (ang θ y + θ / 2) := by
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have h4 : ∑ i, ρ i / Real.sqrt q * ang (v i) y = (∑ i, ρ i * ang (v i) y) / Real.sqrt q := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3, h4]
  by_cases hq : Real.sqrt q = 0
  · simp [hq]
  · field_simp
    ring

end Mean

end IGBlueprint.Lib.N24_1Fin
