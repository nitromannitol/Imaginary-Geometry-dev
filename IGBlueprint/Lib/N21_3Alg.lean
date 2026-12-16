import IGBlueprint.Seeds

set_option autoImplicit false
noncomputable section

open Real

/-! # Node 21.3: the algebra of the two circle marks

The exact identities used in IG.tex 9147-9244 (the center equation, (separate) and the equation
of `Y = 1 − cos θ`). With `c = 1/√q`, `u = ρ/(2√q)`, `d = c + u`:

* `cc_add_uu`: `d = r/(2π)`, and `dd_pos` for a good seed;
* `drift_identity`: `c + A − 1/(2c) = u` (used to substitute in `d(cW + uV)`);
* `rank_two`: the differential of `(w, v) ↦ (cw + uv, cW + uV)` is injective when `cu ≠ 0`
  and `W ≠ V` (`W = e^{-iw}`, `V = e^{-iv}`);
* `circle_sum_div`: `(W + V)/(i(W − V)) = cot(θ/2)`, `θ = w − v`, whence `dv = −cot(θ/2) dt`;
* `sep_drift`: `u/c + 1 = d/c`, the drift `(d/c) cot(θ/2)` of `θ`;
* `Y_eq`: `(d² − |cW + uV|²)/(2cu) = 1 − cos θ`;
* `Y_bracket`: `Y(2 − Y) = sin² θ`, the bracket `d⟨Y⟩ = c⁻² Y (2 − Y) dt`;
* `sin_mul_cot_half`: `sin θ · cot(θ/2) = 1 + cos θ`, the drift of `Y`;
* `Y_drift_at_zero`: at `θ = 0` the drift is `2d/c + 1/(2c²) > 0`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-- `c = 1/√q`. -/
def cc (p : Seed) : ℝ := 1 / Real.sqrt p.q
/-- `u = ρ/(2√q)`. -/
def uu (p : Seed) : ℝ := p.ρ / (2 * Real.sqrt p.q)

theorem cc_add_uu (p : Seed) (hq : 0 < p.q) : cc p + uu p = p.r / fullTurn := by
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq
  simp only [cc, uu, Seed.r, fullTurn, lam, InteractingSLE.sleLambda]
  field_simp
  ring

theorem dd_pos (p : Seed) (hp : p.good) : 0 < cc p + uu p := by
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1
  have : cc p + uu p = (p.ρ + 2) / (2 * Real.sqrt p.q) := by
    simp only [cc, uu]; field_simp; ring
  rw [this]
  exact div_pos (by linarith [hp.2]) (by positivity)

theorem cc_pos (p : Seed) (hq : 0 < p.q) : 0 < cc p := by
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq
  simp only [cc]; positivity

/-- **The drift identity** `c + A − 1/(2c) = u`. -/
theorem drift_identity (p : Seed) (hq : 0 < p.q) : cc p + p.A - 1 / (2 * cc p) = uu p := by
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq
  have hsq : Real.sqrt p.q ^ 2 = p.q := Real.sq_sqrt hq.le
  simp only [cc, uu, Seed.A, Seed.r, Seed.σ, fullTurn, lam, InteractingSLE.sleLambda, chi,
    QuantumZipper.chiC]
  field_simp
  rw [hsq]
  ring

/-- **Rank two.** -/
theorem rank_two {c u : ℝ} (hc : c ≠ 0) (hu : u ≠ 0) {W V : ℂ} (hWV : W ≠ V) {a b : ℝ}
    (h1 : c * a + u * b = 0) (h2 : (c : ℂ) * W * a + (u : ℂ) * V * b = 0) : a = 0 ∧ b = 0 := by
  have hb : (u : ℂ) * b = -(c * a) := by exact_mod_cast (eq_neg_of_add_eq_zero_right h1)
  have h3 : (c : ℂ) * a * (W - V) = 0 := by
    have : (c : ℂ) * W * a + (u : ℂ) * V * b = (c : ℂ) * W * a + V * ((u : ℂ) * b) := by ring
    rw [this, hb] at h2
    linear_combination h2
  rcases mul_eq_zero.1 h3 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd (by exact_mod_cast h) hc
    · have ha : a = 0 := by exact_mod_cast h
      refine ⟨ha, ?_⟩
      rw [ha, mul_zero, zero_add] at h1
      exact (mul_eq_zero.1 h1).resolve_left hu
  · exact absurd (sub_eq_zero.1 h) hWV

/-- `W = e^{-iw}`. -/
def circ (w : ℝ) : ℂ := Complex.exp (-(w : ℂ) * Complex.I)

theorem circle_sum_div {w v : ℝ} (hs : Real.sin ((w - v) / 2) ≠ 0) :
    (circ w + circ v) / (Complex.I * (circ w - circ v)) = (Real.cot ((w - v) / 2) : ℂ) := by
  set θ := (w - v) / 2
  set m := (w + v) / 2
  have hw : circ w = Complex.exp (-(m : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [circ, ← Complex.exp_add]; congr 1; simp only [m, θ]; push_cast; ring
  have hv : circ v = Complex.exp (-(m : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [circ, ← Complex.exp_add]; congr 1; simp only [m, θ]; push_cast; ring
  have hE : Complex.exp (-(m : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hsC : Complex.sin θ ≠ 0 := by exact_mod_cast hs
  have e1 : Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I) =
      2 * Complex.cos θ := by
    rw [Complex.cos, show -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) by ring]; ring
  have e2 : Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) =
      -2 * Complex.I * Complex.sin θ := by
    rw [Complex.sin, show -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) by ring]
    field_simp
    ring_nf
    rw [Complex.I_sq]; ring
  rw [hw, hv, ← mul_add, ← mul_sub, e1, e2, Real.cot_eq_cos_div_sin]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]; ring

/-- The drift coefficient of `θ`. -/
theorem sep_drift {c u : ℝ} (hc : c ≠ 0) : u / c + 1 = (c + u) / c := by
  field_simp; ring

theorem normSq_circ_sum (c u w v : ℝ) :
    Complex.normSq ((c : ℂ) * circ w + (u : ℂ) * circ v) =
      c ^ 2 + u ^ 2 + 2 * c * u * Real.cos (w - v) := by
  have hw : circ w = ⟨Real.cos w, -Real.sin w⟩ := by
    apply Complex.ext <;> simp [circ, Complex.exp_re, Complex.exp_im, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re]
  have hv : circ v = ⟨Real.cos v, -Real.sin v⟩ := by
    apply Complex.ext <;> simp [circ, Complex.exp_re, Complex.exp_im, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re]
  rw [hw, hv, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq w, Real.sin_sq_add_cos_sq v]

/-- **`Y = 1 − cos θ`.** -/
theorem Y_eq {c u : ℝ} (hc : c ≠ 0) (hu : u ≠ 0) (w v : ℝ) :
    ((c + u) ^ 2 - Complex.normSq ((c : ℂ) * circ w + (u : ℂ) * circ v)) / (2 * c * u) =
      1 - Real.cos (w - v) := by
  rw [normSq_circ_sum]
  field_simp
  ring

/-- The bracket of `Y`. -/
theorem Y_bracket (θ : ℝ) : (1 - Real.cos θ) * (2 - (1 - Real.cos θ)) = Real.sin θ ^ 2 := by
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The drift of `Y`: `sin θ cot(θ/2) = 1 + cos θ`. -/
theorem sin_mul_cot_half {θ : ℝ} (hs : Real.sin (θ / 2) ≠ 0) :
    Real.sin θ * Real.cot (θ / 2) = 1 + Real.cos θ := by
  have h2 : θ = 2 * (θ / 2) := by ring
  rw [Real.cot_eq_cos_div_sin, h2, Real.sin_two_mul, Real.cos_two_mul,
    show 2 * (θ / 2) / 2 = θ / 2 by ring]
  field_simp
  ring

/-- At `θ = 0` the drift of `Y` is `2d/c + 1/(2c²)`, strictly positive. -/
theorem Y_drift_at_zero {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : 0 < 2 * d / c + 1 / (2 * c ^ 2) := by
  positivity

end IGBlueprint.Lib.N21_3
