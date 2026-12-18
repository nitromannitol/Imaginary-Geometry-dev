import IGBlueprint.Lib.MathlibAll

/-!
# Node 10.1: the deterministic core of the Lyapunov argument

IG.tex 3573-3642 (proof of Lemma `variableprotected`, which also proves `frontcap`, node 10.1).
In the clock `s = -log H` with `Y = (1 + Z)⁻¹`, `ib = 1/β = κ/4`:

* `drift_Y_le`: the drift of `Y` after the summation by parts bounds `p ≤ B`,
  `q ≥ r - C Z/(N + Z)` (IG.tex 3581, 3612-3619).
* `drift_J_le`: the drift of `J^α`, divided by `α J^(α-1)`, is at most `-d Y/2`
  (IG.tex 3630-3635), given `E ≤ -α D'` and `Y D/J ≤ -D'`.
* `drift_D`: these two bounds on `D = B/(2αA) + b/(N-1)` from the real equations
  `A' = A(A+1)/(A-Z)` and `N' = N(N-1)Y/(1+(N-1)Y)` (IG.tex 3621-3629).
* `J_le_of_twoB`: `J ≤ 5/4 + b` once `A ≥ 2B/α` and `N ≥ 2` (IG.tex 3637).
* `super_drift_le`: `Q^a (1/4 + J^α)` has nonpositive drift when
  `a (J^(1-α)/4 + J) ≤ α d/2` (IG.tex 3638-3639).
* `ge_exp_sub_one`, `le_add_self_of_deriv_le`, `ge_of_deriv_nonneg`: the comparisons
  `A ≥ e^s - 1`, `log Q ≤ log Q(0) + s`, `N ≥ N(0)` (IG.tex 3606).
-/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N10_1

/-- **The drift of `Y`** (IG.tex 3612-3619): with `p ≤ B` and `q ≥ r - C Z/(N + Z)`,
`Y [(2/β - 1)(1 - Y) - (2 + q)/2 + p Z/(2(A - Z))] ≤ Y [(2/β - 1)(1 - Y) - (2 + r)/2] + E`. -/
theorem drift_Y_le {ib Y Z A N p q r C B : ℝ} (hZ : 0 ≤ Z) (hYZ : Y * (1 + Z) = 1)
    (hAZ : Z < A) (hN : 1 ≤ N) (hp : p ≤ B) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hq : r - C * (Z / (N + Z)) ≤ q) :
    Y * ((2 * ib - 1) * (1 - Y) - (2 + q) / 2 + p * Z / (2 * (A - Z))) ≤
      Y * ((2 * ib - 1) * (1 - Y) - (2 + r) / 2) +
        (B / (2 * (A - Z)) + C * Y / (2 * (1 + (N - 1) * Y))) := by
  have hY0 : 0 < Y := by nlinarith
  have hYZ0 : 0 ≤ Y * Z := mul_nonneg hY0.le hZ
  have hYZ1 : Y * Z ≤ 1 := by nlinarith
  have hAZ' : 0 < 2 * (A - Z) := by linarith
  have h1 : Y * (p * Z / (2 * (A - Z))) ≤ B / (2 * (A - Z)) := by
    rw [← mul_div_assoc]
    refine (div_le_div_iff_of_pos_right hAZ').2 ?_
    rcases le_total p 0 with hp0 | hp0
    · nlinarith [mul_le_mul_of_nonneg_right hp0 hYZ0]
    · nlinarith [mul_le_mul_of_nonneg_left hYZ1 hp0]
  have hNZ : 0 < N + Z := by linarith
  have hden : 0 < 1 + (N - 1) * Y := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ N - 1 by linarith) hY0.le]
  have h2 : Z / (N + Z) ≤ 1 / (1 + (N - 1) * Y) := by
    rw [div_le_div_iff₀ hNZ hden]
    nlinarith [mul_le_mul_of_nonneg_left hYZ1 (show (0 : ℝ) ≤ N - 1 by linarith)]
  have h4 : r - q ≤ C * (1 / (1 + (N - 1) * Y)) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hC]
  have h3 : Y * (r - q) ≤ C * Y / (1 + (N - 1) * Y) :=
    calc Y * (r - q) ≤ Y * (C * (1 / (1 + (N - 1) * Y))) := mul_le_mul_of_nonneg_left h4 hY0.le
      _ = C * Y / (1 + (N - 1) * Y) := by ring
  have h5 : C * Y / (2 * (1 + (N - 1) * Y)) = (C * Y / (1 + (N - 1) * Y)) / 2 := by
    rw [mul_comm (2 : ℝ), ← div_div]
  have expand : Y * ((2 * ib - 1) * (1 - Y) - (2 + q) / 2 + p * Z / (2 * (A - Z))) =
      Y * ((2 * ib - 1) * (1 - Y) - (2 + r) / 2) + Y * (r - q) / 2 +
        Y * (p * Z / (2 * (A - Z))) := by ring
  rw [expand, h5]
  linarith

/-- **The drift of `J^α`** (IG.tex 3630-3635). With `σ² = 2 Y² (1 - Y) ib` the drift of `J^α`
divided by `α J^(α-1)` is `μ_Y + D' - (1 - α) σ²/(2J)`; under `E ≤ -α D'`, `Y D/J ≤ -D'` it is at
most `-d Y/2`. -/
theorem drift_J_le {α ib d Y D D' E : ℝ} (hib0 : 0 ≤ ib) (hib1 : ib ≤ 1) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hαd : α * ib ≤ d / 2) (hd : 0 ≤ d) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (hD : 0 ≤ D)
    (hJ : 0 < Y + D) (hE : E ≤ -α * D') (hD' : Y * D / (Y + D) ≤ -D') :
    Y * ((2 * ib - 1) * (1 - Y) - d) + E + D' -
      (1 - α) * (2 * Y ^ 2 * (1 - Y) * ib) / (2 * (Y + D)) ≤ -d * Y / 2 := by
  have hJ' : Y + D ≠ 0 := hJ.ne'
  have hw0 : 0 ≤ Y * D / (Y + D) := div_nonneg (mul_nonneg hY0 hD) hJ.le
  have hterm : (1 - α) * (2 * Y ^ 2 * (1 - Y) * ib) / (2 * (Y + D)) =
      (1 - α) * (1 - Y) * ib * (Y - Y * D / (Y + D)) := by
    field_simp
    ring
  have h1 : (1 - α) * (1 - Y) * ib * (Y * D / (Y + D)) ≤ (1 - α) * (Y * D / (Y + D)) := by
    have hle : (1 - Y) * ib ≤ 1 := mul_le_one₀ (by linarith) hib0 hib1
    have hx : 0 ≤ (1 - α) * (Y * D / (Y + D)) := mul_nonneg (by linarith) hw0
    nlinarith [mul_le_mul_of_nonneg_left hle hx]
  have h2 : Y * (1 - Y) * ((2 * ib - 1) - (1 - α) * ib) ≤ Y * (d / 2) := by
    have hc : (2 * ib - 1) - (1 - α) * ib ≤ d / 2 := by nlinarith
    have hY1' : 0 ≤ Y * (1 - Y) := mul_nonneg hY0 (by linarith)
    calc Y * (1 - Y) * ((2 * ib - 1) - (1 - α) * ib) ≤ Y * (1 - Y) * (d / 2) :=
          mul_le_mul_of_nonneg_left hc hY1'
      _ ≤ Y * (d / 2) := by nlinarith [mul_nonneg (sq_nonneg Y) hd]
  have h3 : (1 - α) * (D' + Y * D / (Y + D)) ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left (show D' + Y * D / (Y + D) ≤ 0 by linarith)
      (show (0 : ℝ) ≤ 1 - α by linarith)]
  rw [hterm]
  nlinarith [h1, h2, h3, hE]

/-- **The bounds on `D`** (IG.tex 3621-3629). With `u = B/(2αA)`, `v = b/(N-1)` and the real
equations for `A` and `N`, the rate `du + dv = -D'` satisfies `E ≤ α (du + dv)` and
`Y D/(Y + D) ≤ du + dv`. Here `b = 0` (when `C = 0`) or `b ≥ 1`, and `C ≤ 2 α b`. -/
theorem drift_D {α B b C A N Y Z A' N' : ℝ} (hα : 0 < α) (hB : 0 ≤ B) (hb : b = 0 ∨ 1 ≤ b)
    (hCb : C ≤ 2 * α * b) (hA : 0 < A) (hZ : 0 ≤ Z) (hAZ : Z < A) (hN : 1 < N) (hY0 : 0 < Y)
    (hA' : A' = A * (A + 1) / (A - Z)) (hN' : N' = N * (N - 1) * Y / (1 + (N - 1) * Y)) :
    B / (2 * (A - Z)) + C * Y / (2 * (1 + (N - 1) * Y)) ≤
        α * (B * A' / (2 * α * A ^ 2) + b * N' / (N - 1) ^ 2) ∧
      Y * (B / (2 * α * A) + b / (N - 1)) / (Y + (B / (2 * α * A) + b / (N - 1))) ≤
        B * A' / (2 * α * A ^ 2) + b * N' / (N - 1) ^ 2 := by
  have hAZ0 : 0 < A - Z := by linarith
  have hN1 : 0 < N - 1 := by linarith
  have hden : 0 < 1 + (N - 1) * Y := by nlinarith [mul_pos hN1 hY0]
  have hAZ0' := hAZ0.ne'
  have hN1' := hN1.ne'
  have hden' := hden.ne'
  have hA0' := hA.ne'
  have hα' := hα.ne'
  have hb0 : 0 ≤ b := by rcases hb with h | h <;> linarith
  have hk1 : 1 ≤ (A + 1) / A := by rw [le_div_iff₀ hA]; linarith
  have hk2 : 1 ≤ (A + 1) / (A - Z) := by rw [le_div_iff₀ hAZ0]; linarith
  have hk3 : 1 ≤ N / (N - 1) := by rw [le_div_iff₀ hN1]; linarith
  have hB2 : 0 ≤ B / (2 * (A - Z)) := div_nonneg hB (by linarith)
  have hu0 : 0 ≤ B / (2 * α * A) := div_nonneg hB (by positivity)
  have hv0 : 0 ≤ b / (N - 1) := div_nonneg hb0 hN1.le
  have hbY : 0 ≤ b * Y / (1 + (N - 1) * Y) := div_nonneg (mul_nonneg hb0 hY0.le) hden.le
  have hdu : α * (B * A' / (2 * α * A ^ 2)) = B / (2 * (A - Z)) * ((A + 1) / A) := by
    rw [hA']
    field_simp
  have hdu' : B * A' / (2 * α * A ^ 2) = B / (2 * α * A) * ((A + 1) / (A - Z)) := by
    rw [hA']
    field_simp
  have hdv : b * N' / (N - 1) ^ 2 = b * Y / (1 + (N - 1) * Y) * (N / (N - 1)) := by
    rw [hN']
    field_simp
  have hdv_ge : b * Y / (1 + (N - 1) * Y) ≤ b * N' / (N - 1) ^ 2 := by
    rw [hdv]
    exact le_mul_of_one_le_right hbY hk3
  have hdv0 : 0 ≤ b * N' / (N - 1) ^ 2 := hbY.trans hdv_ge
  refine ⟨?_, ?_⟩
  · have i1 : B / (2 * (A - Z)) ≤ α * (B * A' / (2 * α * A ^ 2)) := by
      rw [hdu]
      exact le_mul_of_one_le_right hB2 hk1
    have i2 : C * Y / (2 * (1 + (N - 1) * Y)) ≤ α * (b * Y / (1 + (N - 1) * Y)) := by
      have e1 : C * Y / (2 * (1 + (N - 1) * Y)) = C / 2 * (Y / (1 + (N - 1) * Y)) := by
        rw [mul_comm (2 : ℝ), ← div_div]
        ring
      have e2 : α * (b * Y / (1 + (N - 1) * Y)) = α * b * (Y / (1 + (N - 1) * Y)) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hY0.le hden.le)
    have i3 : α * (b * Y / (1 + (N - 1) * Y)) ≤ α * (b * N' / (N - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hdv_ge hα.le
    rw [mul_add α]
    linarith
  · set u := B / (2 * α * A) with hu
    set v := b / (N - 1) with hv
    have hJ : 0 < Y + (u + v) := by linarith
    rw [mul_add, add_div]
    have hupart : Y * u / (Y + (u + v)) ≤ u := by
      rw [div_le_iff₀ hJ]
      nlinarith [mul_nonneg hu0 hv0, mul_nonneg hu0 hu0]
    have hudu : u ≤ B * A' / (2 * α * A ^ 2) := by
      rw [hdu']
      exact le_mul_of_one_le_right hu0 hk2
    have hvpart : Y * v / (Y + (u + v)) ≤ b * N' / (N - 1) ^ 2 := by
      rcases hb with h0 | h1
      · have : v = 0 := by rw [hv, h0, zero_div]
        rw [this, mul_zero, zero_div]
        exact hdv0
      · have hYv : 0 < Y + v := by linarith
        have s1 : Y * v / (Y + (u + v)) ≤ Y * v / (Y + v) := by
          rw [div_le_div_iff₀ hJ hYv]
          nlinarith [mul_nonneg (mul_nonneg hY0.le hv0) hu0]
        have hv' : v * (N - 1) = b := by
          rw [hv]
          field_simp
        have s2 : Y * v / (Y + v) ≤ b * Y / (1 + (N - 1) * Y) := by
          rw [div_le_div_iff₀ hYv hden]
          have e : Y * v * (1 + (N - 1) * Y) = Y * v + Y * Y * (v * (N - 1)) := by ring
          rw [e, hv']
          nlinarith [mul_nonneg (mul_nonneg hY0.le hv0) (show (0 : ℝ) ≤ b - 1 by linarith)]
        linarith
    linarith

/-- **`J` is bounded late** (IG.tex 3637): once `A ≥ 2B/α` and `N ≥ 2`, `J ≤ 5/4 + b`. -/
theorem J_le_of_twoB {α B b A N Y : ℝ} (hα : 0 < α) (hB : 0 ≤ B) (hb : 0 ≤ b) (hA0 : 0 < A)
    (hA : 2 * B / α ≤ A) (hN : 2 ≤ N) (hY : Y ≤ 1) :
    Y + (B / (2 * α * A) + b / (N - 1)) ≤ 5 / 4 + b := by
  have h1 : B / (2 * α * A) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hα).1 hA
    linarith
  have h2 : b / (N - 1) ≤ b := div_le_self hb (by linarith)
  linarith

/-- **The supermartingale drift** (IG.tex 3638-3639). `log Q` has rate `Y`, so the drift of
`Q^a (1/4 + J^α)` divided by `Q^a` is `a Y (1/4 + J^α) + G'` with `G'` the drift of `J^α`;
it is nonpositive when `a (J^(1-α)/4 + J) ≤ α d/2`. -/
theorem super_drift_le {a α d Y J G' : ℝ} (hJ : 0 < J) (hY : 0 ≤ Y)
    (ha : a * (J ^ (1 - α) / 4 + J) ≤ α * d / 2)
    (hG' : G' ≤ α * J ^ (α - 1) * (-d * Y / 2)) :
    a * Y * (1 / 4 + J ^ α) + G' ≤ 0 := by
  have hp : 0 < J ^ (α - 1) := Real.rpow_pos_of_pos hJ _
  have e1 : J ^ (1 - α) * J ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hJ, show (1 - α) + (α - 1) = (0 : ℝ) by ring, Real.rpow_zero]
  have e2 : J * J ^ (α - 1) = J ^ α := by
    have := Real.rpow_add hJ 1 (α - 1)
    rw [Real.rpow_one, show (1 : ℝ) + (α - 1) = α by ring] at this
    exact this.symm
  have key : a * (J ^ (1 - α) / 4 + J) * J ^ (α - 1) = a * (1 / 4 + J ^ α) := by
    have : a * (J ^ (1 - α) / 4 + J) * J ^ (α - 1) =
        a * ((J ^ (1 - α) * J ^ (α - 1)) / 4 + J * J ^ (α - 1)) := by ring
    rw [this, e1, e2]
  have h2 : a * (1 / 4 + J ^ α) ≤ α * d / 2 * J ^ (α - 1) := by
    rw [← key]
    exact mul_le_mul_of_nonneg_right ha hp.le
  have h3 : Y * (a * (1 / 4 + J ^ α)) ≤ Y * (α * d / 2 * J ^ (α - 1)) :=
    mul_le_mul_of_nonneg_left h2 hY
  nlinarith [h3, hG']

/-- **Comparison `A ≥ e^s - 1`** (IG.tex 3606): from `A' ≥ A + 1` and `A(0) ≥ 0`. -/
theorem ge_exp_sub_one {A A' : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn A (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt A (A' s) s) (h' : ∀ s ∈ Ioo 0 T, A s + 1 ≤ A' s)
    (h0 : 0 ≤ A 0) : ∀ s ∈ Icc 0 T, Real.exp s - 1 ≤ A s := by
  set g : ℝ → ℝ := fun s => (A s + 1) * Real.exp (-s) with hg
  have hgd : ∀ s ∈ Ioo 0 T,
      HasDerivAt g (A' s * Real.exp (-s) + (A s + 1) * (Real.exp (-s) * -1)) s := by
    intro s hs
    exact ((hd s hs).add_const 1).mul ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s))
  have hgc : ContinuousOn g (Icc 0 T) :=
    (hc.add continuousOn_const).mul (Real.continuous_exp.comp continuous_neg).continuousOn
  have hmono : MonotoneOn g (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hgc ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hgd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hgd s hs).deriv]
      have := Real.exp_pos (-s)
      nlinarith [h' s hs]
  intro s hs
  have hT : (0 : ℝ) ≤ T := hs.1.trans hs.2
  have hm := hmono ⟨le_rfl, hT⟩ hs hs.1
  simp only [hg, neg_zero, Real.exp_zero, mul_one] at hm
  have e := Real.exp_pos s
  have h2 : (A 0 + 1) * Real.exp s ≤ A s + 1 :=
    calc (A 0 + 1) * Real.exp s ≤ (A s + 1) * Real.exp (-s) * Real.exp s :=
          mul_le_mul_of_nonneg_right hm e.le
      _ = A s + 1 := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  nlinarith [mul_nonneg h0 e.le]

/-- **Monotone comparison**: a nonnegative derivative on `(0, T)` gives `f 0 ≤ f s`. -/
theorem ge_of_deriv_nonneg {f f' : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f (f' s) s) (h' : ∀ s ∈ Ioo 0 T, 0 ≤ f' s) :
    ∀ s ∈ Icc 0 T, f 0 ≤ f s := by
  have hmono : MonotoneOn f (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hc ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hd s hs).deriv]
      exact h' s hs
  intro s hs
  exact hmono ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1

/-- **Comparison `log Q ≤ log Q(0) + s`** (IG.tex 3606): from `(log Q)' = Y ≤ 1`. -/
theorem le_add_self_of_deriv_le {L L' : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn L (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt L (L' s) s) (h' : ∀ s ∈ Ioo 0 T, L' s ≤ 1) :
    ∀ s ∈ Icc 0 T, L s ≤ L 0 + s := by
  have := ge_of_deriv_nonneg (f := fun s => s - L s) (f' := fun s => 1 - L' s)
    (continuousOn_id.sub hc) (fun s hs => (hasDerivAt_id' s).sub (hd s hs))
    (fun s hs => by linarith [h' s hs])
  intro s hs
  have h : 0 - L 0 ≤ s - L s := this s hs
  linarith

end IGBlueprint.Lib.N10_1
