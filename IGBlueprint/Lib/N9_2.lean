import IGBlueprint.Chordal

/-!
# Node 9.2: deterministic steps of the printed route

IG.tex 3573-3646. The probabilistic core (Itô in the `s` clock and optional stopping for
`Q^a (1/4 + J^α)`) is not here. This file holds:

* `CapPower` (restated from `S09` with an identical body) and its monotonicity in `a`, `B`, `C`;
* the comparison `A ≥ e^s - 1` from `A' ≥ A + 1`, and `Q ≤ e^s` from `(log Q)' = Y ≤ 1`;
* the drift inequality for `J^α` (`drift_le`): the bracket is at most `-dY/2`;
* the supermartingale condition for `Q^a (1/4 + J^α)` (`supermart_coeff`);
* the exponent check for `r = avoid k`, `C = 0`: `a = k/32`, `α = 1/2`, `d = k/4`, `J ≤ 5/4`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N9_2

open IGBlueprint

def approaches (x h : ℝ) : Set Curve :=
  {c | (c.finiteTrace ∩ Metric.ball (x : ℂ) (h * |x|)).Nonempty}

def CapPower (k B r remote a C : ℝ) : Prop :=
  ∀ w : Word, w.ready →
    (∀ z, 0 ≤ z → w.cum .left z ≤ B) →
    ∀ x : ℝ, 0 < x →
    (∀ z ∈ Ico 0 (2*x), r ≤ w.cum .right z) →
    (∀ z, 2*x ≤ z → remote ≤ w.cum .right z) →
    ∀ h ∈ Ioo (0 : ℝ) (1/8), (chordal k w).real (approaches x h) ≤ C * h^a

/-! ### Monotonicity of `CapPower` -/

theorem CapPower.mono_a {k B r m a a' C : ℝ} (ha : a' ≤ a) (hC : 0 ≤ C)
    (h : CapPower k B r m a C) : CapPower k B r m a' C := by
  intro w hw hl x hx hr hm h' hh
  refine (h w hw hl x hx hr hm h' hh).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh.1 (by linarith [hh.2]) ha) hC

theorem CapPower.mono_B {k B B' r m a C : ℝ} (hB : B' ≤ B) (h : CapPower k B r m a C) :
    CapPower k B' r m a C := fun w hw hl x hx hr hm h' hh =>
  h w hw (fun z hz => (hl z hz).trans hB) x hx hr hm h' hh

theorem CapPower.mono_C {k B r m a C C' : ℝ} (hC : C ≤ C') (h : CapPower k B r m a C) :
    CapPower k B r m a C' := by
  intro w hw hl x hx hr hm h' hh
  refine (h w hw hl x hx hr hm h' hh).trans ?_
  exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hh.1.le _)

/-! ### The real equations: comparisons -/

/-- `A' ≥ A + 1` and `A 0 ≥ 0` give `A s ≥ e^s - 1`. -/
theorem exp_sub_one_le {A A' : ℝ → ℝ} {S : ℝ} (hc : ContinuousOn A (Icc 0 S))
    (hd : ∀ s ∈ Ioo 0 S, HasDerivAt A (A' s) s) (hA : ∀ s ∈ Ioo 0 S, A s + 1 ≤ A' s)
    (h0 : 0 ≤ A 0) : ∀ s ∈ Icc 0 S, Real.exp s - 1 ≤ A s := by
  let f : ℝ → ℝ := fun s => (A s + 1) * Real.exp (-s)
  have hfd : ∀ x ∈ Ioo 0 S, HasDerivAt f (A' x * Real.exp (-x) + (A x + 1) * (-Real.exp (-x))) x := by
    intro x hx
    have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-x)) x := by
      have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      rw [mul_neg_one] at h
      exact h
    exact ((hd x hx).add_const 1).mul he
  have hmono : MonotoneOn f (Icc 0 S) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 S) ?_ ?_ ?_
    · exact (hc.add continuousOn_const).mul (Real.continuous_exp.comp continuous_neg).continuousOn
    · rw [interior_Icc]
      exact fun x hx => (hfd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hfd x hx).deriv]
      have := hA x hx
      have hp := Real.exp_pos (-x)
      nlinarith
  intro s hs
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hs.1.trans hs.2⟩
  have hle := hmono h0S hs hs.1
  simp only [f, neg_zero, Real.exp_zero, mul_one] at hle
  have hes := Real.exp_pos s
  have e : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have h1 : (A 0 + 1) * Real.exp s ≤ A s + 1 := by
    have := mul_le_mul_of_nonneg_right hle hes.le
    calc (A 0 + 1) * Real.exp s ≤ (A s + 1) * Real.exp (-s) * Real.exp s := this
      _ = A s + 1 := by rw [mul_assoc, e, mul_one]
  nlinarith

/-- `Q' = Q Y` with `Y ≤ 1`, `Q ≥ 0` and `Q 0 ≤ 1` give `Q s ≤ e^s`. -/
theorem le_exp_of_logDeriv {Q Y : ℝ → ℝ} {S : ℝ} (hc : ContinuousOn Q (Icc 0 S))
    (hd : ∀ s ∈ Ioo 0 S, HasDerivAt Q (Q s * Y s) s) (hY : ∀ s ∈ Ioo 0 S, Y s ≤ 1)
    (hQ : ∀ s ∈ Ioo 0 S, 0 ≤ Q s) (h0 : Q 0 ≤ 1) : ∀ s ∈ Icc 0 S, Q s ≤ Real.exp s := by
  let f : ℝ → ℝ := fun s => Q s * Real.exp (-s)
  have hfd : ∀ x ∈ Ioo 0 S, HasDerivAt f (Q x * Y x * Real.exp (-x) + Q x * (-Real.exp (-x))) x := by
    intro x hx
    have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-x)) x := by
      have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      rw [mul_neg_one] at h
      exact h
    exact (hd x hx).mul he
  have hanti : AntitoneOn f (Icc 0 S) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 S) ?_ ?_ ?_
    · exact hc.mul (Real.continuous_exp.comp continuous_neg).continuousOn
    · rw [interior_Icc]
      exact fun x hx => (hfd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hfd x hx).deriv]
      have h1 := hY x hx
      have h2 := hQ x hx
      have hp := Real.exp_pos (-x)
      have : Q x * Y x ≤ Q x := by nlinarith
      nlinarith
  intro s hs
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hs.1.trans hs.2⟩
  have hle := hanti h0S hs hs.1
  simp only [f, neg_zero, Real.exp_zero, mul_one] at hle
  have hes := Real.exp_pos s
  have e : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have h1 : Q s ≤ Q 0 * Real.exp s := by
    have := mul_le_mul_of_nonneg_right hle hes.le
    calc Q s = Q s * Real.exp (-s) * Real.exp s := by rw [mul_assoc, e, mul_one]
      _ ≤ Q 0 * Real.exp s := this
  nlinarith

/-! ### The drift of `J^α` and the supermartingale condition -/

/-- The bracket in the drift of `J^α`, divided by `α J^{α-1}`, is at most `-dY/2`. -/
theorem drift_le {Y D J E D' α β d : ℝ} (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (hD : 0 ≤ D)
    (hJpos : 0 < J) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hαβ : α ≤ β * d / 2) (hβ : 1 ≤ β)
    (hE : E ≤ -α * D') (hD' : Y * D / J ≤ -D') :
    Y * (((1 + α) / β - 1) * (1 - Y) - d) + E + D' + (1 - α) * Y * (1 - Y) * D / (β * J)
      ≤ -d * Y / 2 := by
  have hβ0 : 0 < β := by linarith
  have hd0 : 0 ≤ d := by
    by_contra hc
    have : β * d < 0 := mul_neg_of_pos_of_neg hβ0 (not_le.1 hc)
    linarith
  have hYDJ : 0 ≤ Y * D / J := div_nonneg (mul_nonneg hY0 hD) hJpos.le
  have h1 : (1 - α) * Y * (1 - Y) * D / (β * J) ≤ (1 - α) * (Y * D / J) := by
    have e : (1 - α) * Y * (1 - Y) * D / (β * J) = (1 - α) * (Y * D / J) * ((1 - Y) / β) := by
      field_simp
    rw [e]
    refine mul_le_of_le_one_right (mul_nonneg (by linarith) hYDJ) ?_
    rw [div_le_one hβ0]
    linarith
  set X := (1 + α) / β - 1 with hX
  have hXle : X ≤ d / 2 := by
    have e : X = (1 / β - 1) + α / β := by rw [hX]; ring
    have h2 : 1 / β ≤ 1 := by rw [div_le_one hβ0]; exact hβ
    have h3 : α / β ≤ d / 2 := by
      rw [div_le_iff₀ hβ0]
      linarith
    linarith
  have h4 : X * (1 - Y) ≤ d / 2 := by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : X - d / 2 ≤ 0)
      (by linarith : (0 : ℝ) ≤ 1 - Y), mul_nonneg hd0 hY0]
  have h5 : Y * (X * (1 - Y) - d) ≤ Y * (d / 2 - d) :=
    mul_le_mul_of_nonneg_left (by linarith) hY0
  have h6 : (1 - α) * (Y * D / J + D') ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith

/-- The supermartingale condition for `Q^a (1/4 + J^α)` when `(log Q)' = Y`. -/
theorem supermart_coeff {a α d J : ℝ} (hJ : 0 < J)
    (hcond : a * (J ^ (1 - α) / 4 + J) ≤ α * d / 2) :
    a * (1 / 4 + J ^ α) - α * d * J ^ (α - 1) / 2 ≤ 0 := by
  have e1 : J ^ (α - 1) * J ^ (1 - α) = 1 := by
    rw [← Real.rpow_add hJ]
    simp
  have e2 : J ^ (α - 1) * J = J ^ α := by
    rw [← Real.rpow_add_one hJ.ne', sub_add_cancel]
  have h3 : J ^ (α - 1) * (a * (J ^ (1 - α) / 4 + J) - α * d / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hJ.le _) (by linarith)
  have h4 : J ^ (α - 1) * (a * (J ^ (1 - α) / 4 + J) - α * d / 2) =
      a * (1 / 4) * (J ^ (α - 1) * J ^ (1 - α)) + a * (J ^ (α - 1) * J) -
        α * d * J ^ (α - 1) / 2 := by ring
  rw [h4, e1, e2] at h3
  linarith

/-- **Exponent check** for `r = avoid k`, `C = 0`: with `β = 4/k`, `d = (2 + avoid k)/2 = k/4`,
`α = min (1/2) (β d/2) = 1/2` and `a = 1/(8β) = k/32`, the condition holds while `J ≤ 5/4`. -/
theorem exponent_check {k J : ℝ} (hk : 0 < k) (hJ : 0 < J) (hJ1 : J ≤ 5 / 4) :
    k / 32 * (J ^ (1 - 1 / 2 : ℝ) / 4 + J) ≤ 1 / 2 * ((2 + avoid k) / 2) / 2 := by
  have hs : J ^ (1 - 1 / 2 : ℝ) ≤ 5 / 4 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    constructor
    · norm_num
    · nlinarith
  have h1 : J ^ (1 - 1 / 2 : ℝ) / 4 + J ≤ 5 / 16 + 5 / 4 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ k / 32)
  unfold avoid
  nlinarith

theorem avoid_params {k : ℝ} (hk : 0 < k) :
    (2 + avoid k) / 2 = k / 4 ∧ (4 / k) * ((2 + avoid k) / 2) / 2 = 1 / 2 ∧ 1 / (8 * (4 / k)) = k / 32 := by
  unfold avoid
  refine ⟨by ring, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

end IGBlueprint.Lib.N9_2
