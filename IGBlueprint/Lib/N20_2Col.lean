import IGBlueprint.Lib.ArcSurvive

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

/-! # Lemma force: the collar contraction near the force point

IG.tex 8722-8727: near the force point `p = cis v` the radial field contracts in the clock
`dA = dt/(2 s²)`, `s = sin((v - w)/2)`. For `‖ζ - p‖ ≤ h s` with `h ≤ 1/2`
(`contraction`):

  `2 Re((F(ζ) - F(p)) conj(ζ - p)) ≤ -(1 - h) ‖ζ - p‖² / s²`,

where `F(ζ) = ζ radQ(ζ cis(-w))` is the radial field at driver `w`. The force point itself moves
by the same field (`ArcFlow.cis_flow_hasDerivWithinAt`), so the distance of a nearby trajectory
to the force point decays like `e^{-(1-h) A}`. -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib

/-- The radial field at driver angle `w`. -/
def radF (w : ℝ) (ζ : ℂ) : ℂ := ζ * radQ (ζ * cis (-w))

theorem radField_eq (W : Angle) (u : ℝ) (ζ : ℂ) : radField W u ζ = radF (W u.toNNReal) ζ := rfl

theorem exp_neg_sub_exp (z : ℂ) :
    Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I) =
      -2 * Complex.I * Complex.sin z := by
  rw [Complex.sin]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `(1 - cis x)² = -4 sin²(x/2) cis x`. -/
theorem one_sub_cis_sq (x : ℝ) :
    (1 - cis x) ^ 2 = -4 * (Real.sin (x / 2) : ℂ) ^ 2 * cis x := by
  have h1 : (1 : ℂ) - cis x = cis (x / 2) *
      (Complex.exp (-((x / 2 : ℝ) : ℂ) * Complex.I) - Complex.exp (((x / 2 : ℝ) : ℂ) *
        Complex.I)) := by
    unfold cis
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have e1 : ((x / 2 : ℝ) : ℂ) * Complex.I + -((x / 2 : ℝ) : ℂ) * Complex.I = 0 := by ring
    have e2 : ((x / 2 : ℝ) : ℂ) * Complex.I + ((x / 2 : ℝ) : ℂ) * Complex.I =
        (x : ℂ) * Complex.I := by push_cast; ring
    rw [e1, e2, Complex.exp_zero]
  rw [h1, exp_neg_sub_exp, ← Complex.ofReal_sin, mul_pow]
  have : (cis (x / 2)) ^ 2 = cis x := by rw [sq, cis_mul_cis]; ring_nf
  rw [this]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem norm_cis' (u : ℝ) : ‖cis u‖ = 1 := norm_cis u

theorem cis_ne_zero (u : ℝ) : cis u ≠ 0 := by
  intro h; have := norm_cis u; rw [h, norm_zero] at this; exact zero_ne_one this

/-- The difference of the radial field at two points. -/
theorem field_diff (ζ p c : ℂ) (h1 : 1 - p * c ≠ 0) (h2 : 1 - ζ * c ≠ 0) :
    ζ * radQ (ζ * c) - p * radQ (p * c) =
      (ζ - p) * (radQ (p * c) + 2 * (ζ * c) / ((1 - ζ * c) * (1 - p * c))) := by
  have h1' : 1 - c * p ≠ 0 := by rwa [mul_comm]
  have h2' : 1 - c * ζ ≠ 0 := by rwa [mul_comm]
  unfold radQ
  field_simp
  ring

theorem kc_sub (a δ : ℂ) (h1 : 1 - a ≠ 0) (h2 : 1 - (a + δ) ≠ 0) :
    2 * (a + δ) / ((1 - (a + δ)) * (1 - a)) - 2 * a / ((1 - a) * (1 - a)) =
      2 * δ / ((1 - (a + δ)) * (1 - a) ^ 2) := by
  field_simp
  ring

theorem kc_zero {x : ℝ} (hs : Real.sin (x / 2) ≠ 0) :
    2 * cis x / ((1 - cis x) * (1 - cis x)) = -((1 / (2 * Real.sin (x / 2) ^ 2) : ℝ) : ℂ) := by
  rw [← sq, one_sub_cis_sq]
  have hc := cis_ne_zero x
  have hs' : (Real.sin (x / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  push_cast
  field_simp
  ring

/-- **The collar contraction.** -/
theorem contraction {w v h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 1 / 2)
    (hs : 0 < Real.sin ((v - w) / 2)) {ζ : ℂ}
    (hζ : ‖ζ - cis v‖ ≤ h * Real.sin ((v - w) / 2)) :
    2 * ((radF w ζ - radF w (cis v)) * conj (ζ - cis v)).re ≤
      -(1 - h) * ‖ζ - cis v‖ ^ 2 / Real.sin ((v - w) / 2) ^ 2 := by
  set s := Real.sin ((v - w) / 2) with hsdef
  have hc1 : ‖cis (-w)‖ = 1 := norm_cis _
  obtain ⟨a, ha⟩ : ∃ a, a = cis v * cis (-w) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (ζ - cis v) * cis (-w) := ⟨_, rfl⟩
  have ha' : a = cis (v - w) := by rw [ha, cis_mul_cis, ← sub_eq_add_neg]
  have hδn : ‖δ‖ = ‖ζ - cis v‖ := by rw [hδ, norm_mul, hc1, mul_one]
  have h1a : ‖1 - a‖ = 2 * s := by rw [ha', norm_one_sub_cis, abs_of_pos hs]
  have hζc : ζ * cis (-w) = a + δ := by rw [ha, hδ]; ring
  have hden : 3 / 2 * s ≤ ‖1 - (a + δ)‖ := by
    have := norm_sub_norm_le (1 - a) δ
    rw [h1a, hδn] at this
    have : h * s ≤ 1 / 2 * s := mul_le_mul_of_nonneg_right hh hs.le
    rw [← sub_sub]
    linarith
  have hne1 : (1 : ℂ) - a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1a; linarith
  have hne2 : (1 : ℂ) - (a + δ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hden; linarith
  have hdiff := field_diff ζ (cis v) (cis (-w)) (by rw [← ha]; exact hne1)
    (by rw [hζc]; exact hne2)
  rw [hζc, ← ha] at hdiff
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℂ, Kc = 2 * (a + δ) / ((1 - (a + δ)) * (1 - a)) := ⟨_, rfl⟩
  have hprod : (radF w ζ - radF w (cis v)) * conj (ζ - cis v) =
      ((‖ζ - cis v‖ ^ 2 : ℝ) : ℂ) * (radQ a + Kc) := by
    simp only [radF]
    rw [hζc, ← ha, hdiff, hKc, mul_comm (ζ - cis v), mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [hprod, Complex.re_ofReal_mul]
  -- the real part of `radQ a` vanishes
  have hre0 : (radQ a).re = 0 := by
    rw [ha', radQ_cis (ne_of_gt hs), Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  -- `Kc` is close to `-1/(2 s²)`
  have hK0 := kc_zero (x := v - w) (ne_of_gt hs)
  rw [← ha'] at hK0
  have hsub := kc_sub a δ hne1 hne2
  rw [hK0, ← hKc] at hsub
  have hnorm : ‖Kc + ((1 / (2 * s ^ 2) : ℝ) : ℂ)‖ ≤ h / (3 * s ^ 2) := by
    have e : Kc + ((1 / (2 * s ^ 2) : ℝ) : ℂ) = 2 * δ / ((1 - (a + δ)) * (1 - a) ^ 2) := by
      rw [← hsub]; ring
    rw [e, norm_div, norm_mul (2 : ℂ) δ, norm_mul (1 - (a + δ)), norm_pow, h1a, hδn,
      Complex.norm_two]
    have hs2 : 0 < s ^ 2 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 2 * ‖ζ - cis v‖ * (3 * s ^ 2) ≤ 2 * (h * s) * (3 * s ^ 2) := by gcongr
    have h4 : 3 / 2 * s * (2 * s) ^ 2 ≤ ‖1 - (a + δ)‖ * (2 * s) ^ 2 := by gcongr
    nlinarith [mul_nonneg hh0 hs.le]
  have hreK : Kc.re ≤ -(1 / (2 * s ^ 2)) + h / (3 * s ^ 2) := by
    have := (Complex.re_le_norm (Kc + ((1 / (2 * s ^ 2) : ℝ) : ℂ))).trans hnorm
    rw [Complex.add_re, Complex.ofReal_re] at this
    linarith
  rw [Complex.add_re, hre0, zero_add]
  have hs2 : 0 < s ^ 2 := by positivity
  have hfin : -(1 / (2 * s ^ 2)) + h / (3 * s ^ 2) ≤ -(1 - h) / (2 * s ^ 2) := by
    have e : -(1 / (2 * s ^ 2)) + h / (3 * s ^ 2) - (-(1 - h) / (2 * s ^ 2)) =
        -(h / (6 * s ^ 2)) := by
      field_simp; ring
    have : 0 ≤ h / (6 * s ^ 2) := by positivity
    linarith
  have hn0 := sq_nonneg ‖ζ - cis v‖
  calc 2 * (‖ζ - cis v‖ ^ 2 * Kc.re) ≤ 2 * (‖ζ - cis v‖ ^ 2 * (-(1 - h) / (2 * s ^ 2))) := by
        gcongr; linarith
    _ = -(1 - h) * ‖ζ - cis v‖ ^ 2 / s ^ 2 := by field_simp

end IGBlueprint.Lib.N20_2
