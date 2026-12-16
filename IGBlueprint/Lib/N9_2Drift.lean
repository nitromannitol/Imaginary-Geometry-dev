import IGBlueprint.Lib.N9_2

/-!
# Node 9.2: the drift of `Q^a (1/4 + J^α)` in the clock `s = -log H`

IG.tex 3583-3639. With `U = R - W > 0`, `V = W - L > 0`, `H = g_τ(1) - R > 0`,
`K = g_τ(2) - R > H` and
`dU = -√κ dB_τ + ((2+q)/U - p/V) dτ`, `dH/dτ = 2/(U+H) - 2/U`, `dτ/ds = U(U+H)/2`, put
`Y = H/(U+H)`, `Z = U/H`, `A = (U+V)/H`, `N = K/H`. This file proves:

* `Y_drift`, `Y_var`: Itô for `Y = H/(U+H)` in the `s` clock: drift
  `Y[(2/β-1)(1-Y) - (2+q)/2 + pZ/(2(A-Z))]` and variance rate `2Y²(1-Y)/β`, `β = 4/κ`
  (IG.tex 3610-3616);
* `Y_drift_le`: with `p ≤ B` and `q ≥ r - CU/(g_τ(2)-W)`, the drift is at most
  `Y[(2/β-1)(1-Y) - d] + E`, `E = B/(2(A-Z)) + CY/(2(1+(N-1)Y))` (IG.tex 3612-3619);
* `D_rates`: with `A' = A(A+1)/(A-Z)`, `N' = N(N-1)Y/(1+(N-1)Y)` and `D = B/(2αA) + b/(N-1)`,
  `E ≤ -αD'` and `YD/J ≤ -D'` (IG.tex 3621-3629);
* `Jalpha_identity`: the Itô correction of `J^α` (IG.tex 3630-3634);
* `generator_le`: the drift of `Q^a (1/4 + J^α)` divided by `Q^a`, namely
  `aY(1/4 + J^α) + αJ^{α-1}(μ + D' + (α-1)σ²/(2J))`, is nonpositive (IG.tex 3638-3639).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N9_2Drift

open IGBlueprint.Lib.N9_2

/-- **Itô drift of `Y = H/(U+H)` in the `s` clock** (IG.tex 3610-3616). -/
theorem Y_drift {κ U V H p q : ℝ} (hκ : 0 < κ) (hU : 0 < U) (hV : 0 < V) (hH : 0 < H) :
    U * (U + H) / 2 * (-(H / (U + H) ^ 2) * ((2 + q) / U - p / V) +
        U / (U + H) ^ 2 * (2 / (U + H) - 2 / U) + κ / 2 * (2 * H / (U + H) ^ 3)) =
      H / (U + H) * ((2 / (4 / κ) - 1) * (1 - H / (U + H)) - (2 + q) / 2 +
        p * (U / H) / (2 * ((U + V) / H - U / H))) := by
  have hUH : 0 < U + H := by linarith
  have := hU.ne'
  have := hV.ne'
  have := hH.ne'
  have := hκ.ne'
  have := hUH.ne'
  have e1 : (U + V) / H - U / H = V / H := by ring
  have e2 : (2 : ℝ) / (4 / κ) = κ / 2 := by field_simp <;> ring
  have e3 : 1 - H / (U + H) = U / (U + H) := by field_simp <;> ring
  rw [e1, e2, e3]
  field_simp <;> ring

/-- **Itô variance rate of `Y` in the `s` clock**: `2Y²(1-Y)/β`. -/
theorem Y_var {κ U H : ℝ} (hκ : 0 < κ) (hU : 0 < U) (hH : 0 < H) :
    U * (U + H) / 2 * (κ * (H / (U + H) ^ 2) ^ 2) =
      2 * (H / (U + H)) ^ 2 * (1 - H / (U + H)) / (4 / κ) := by
  have hUH : 0 < U + H := by linarith
  have := hU.ne'
  have := hH.ne'
  have := hκ.ne'
  have := hUH.ne'
  have e3 : 1 - H / (U + H) = U / (U + H) := by field_simp <;> ring
  rw [e3]
  field_simp <;> ring

/-- **The drift bound** (IG.tex 3612-3619), from `p ≤ B` and `q ≥ r - CU/(g(2)-W)`, where
`g(2) - W = K + U`. -/
theorem Y_drift_le {β U V H K p q r B C Y Z A N : ℝ} (hU : 0 < U) (hV : 0 < V) (hH : 0 < H)
    (hK : 0 < K) (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : p ≤ B) (hq : r - C * U / (K + U) ≤ q)
    (hY : Y = H / (U + H)) (hZ : Z = U / H) (hA : A = (U + V) / H) (hN : N = K / H) :
    Y * ((2 / β - 1) * (1 - Y) - (2 + q) / 2 + p * Z / (2 * (A - Z))) ≤
      Y * ((2 / β - 1) * (1 - Y) - (2 + r) / 2) +
        (B / (2 * (A - Z)) + C * Y / (2 * (1 + (N - 1) * Y))) := by
  have hUH : 0 < U + H := by linarith
  have hKU : 0 < K + U := by linarith
  have := hU.ne'
  have := hV.ne'
  have := hH.ne'
  have := hUH.ne'
  have := hKU.ne'
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hAZ : A - Z = V / H := by rw [hA, hZ]; ring
  have ht0 : 0 ≤ U / (U + H) := by positivity
  have ht1 : U / (U + H) ≤ 1 := (div_le_one hUH).2 (by linarith)
  have hpt : Y * (p * Z / (2 * (A - Z))) ≤ B / (2 * (A - Z)) := by
    have e1 : Y * (p * Z / (2 * (A - Z))) = p * (U / (U + H)) * (H / (2 * V)) := by
      rw [hAZ, hY, hZ]
      field_simp <;> ring
    have e2 : B / (2 * (A - Z)) = B * (H / (2 * V)) := by
      rw [hAZ]
      field_simp <;> ring
    rw [e1, e2]
    have h1 : p * (U / (U + H)) ≤ B :=
      (mul_le_mul_of_nonneg_right hp ht0).trans (mul_le_of_le_one_right hB ht1)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hqt : Y * (-(2 + q) / 2) ≤ Y * (-(2 + r) / 2) + C * Y / (2 * (1 + (N - 1) * Y)) := by
    have eD : 1 + (N - 1) * Y = (K + U) / (U + H) := by
      rw [hY, hN]
      field_simp <;> ring
    have e3 : C * Y / (2 * (1 + (N - 1) * Y)) = C * H / (2 * (K + U)) := by
      rw [eD, hY]
      field_simp <;> ring
    have e4 : Y * (C * U / (K + U) / 2) = U / (U + H) * (C * H / (2 * (K + U))) := by
      rw [hY]
      field_simp <;> ring
    have h1 : -(2 + q) / 2 ≤ -(2 + r) / 2 + C * U / (K + U) / 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hY0
    have h3 : U / (U + H) * (C * H / (2 * (K + U))) ≤ C * H / (2 * (K + U)) :=
      mul_le_of_le_one_left (by positivity) ht1
    rw [e3]
    rw [mul_add, e4] at h2
    linarith
  have expand : Y * ((2 / β - 1) * (1 - Y) - (2 + q) / 2 + p * Z / (2 * (A - Z))) =
      Y * ((2 / β - 1) * (1 - Y)) + Y * (-(2 + q) / 2) + Y * (p * Z / (2 * (A - Z))) := by
    ring
  have expand2 : Y * ((2 / β - 1) * (1 - Y) - (2 + r) / 2) =
      Y * ((2 / β - 1) * (1 - Y)) + Y * (-(2 + r) / 2) := by
    ring
  rw [expand, expand2]
  linarith

/-- `Yv/(Y+v) ≤ bY/(1+(N-1)Y)` for `v = b/(N-1)`, `b ≥ 1` (IG.tex 3628-3629). -/
theorem v_bound {b N Y : ℝ} (hb : 1 ≤ b) (hN : 1 < N) (hY : 0 < Y) :
    Y * (b / (N - 1)) / (Y + b / (N - 1)) ≤ b * Y / (1 + (N - 1) * Y) := by
  have hN1 : 0 < N - 1 := by linarith
  set v := b / (N - 1) with hvdef
  have hv0 : 0 ≤ v := by rw [hvdef]; exact div_nonneg (by linarith) hN1.le
  have hv : v * (N - 1) = b := div_mul_cancel₀ b hN1.ne'
  have hden : 0 < 1 + (N - 1) * Y := by have := mul_pos hN1 hY; linarith
  rw [div_le_div_iff₀ (by linarith) hden]
  have hv2 : Y ^ 2 * (v * (N - 1)) = Y ^ 2 * b := by rw [hv]
  nlinarith [mul_nonneg (mul_nonneg hY.le hv0) (sub_nonneg.2 hb)]

/-- **The rates of `D`** (IG.tex 3621-3629): `E ≤ -αD'` and `YD/(Y+D) ≤ -D'`. -/
theorem D_rates {α B b C A Z N Y A' N' D D' : ℝ} (hα : 0 < α) (hB : 0 ≤ B)
    (hb : b = 0 ∨ 1 ≤ b) (hCb : C ≤ 2 * α * b) (hZ : 0 ≤ Z) (hZA : Z < A)
    (hN : 1 < N) (hY0 : 0 < Y)
    (hA' : A' = A * (A + 1) / (A - Z)) (hN' : N' = N * (N - 1) * Y / (1 + (N - 1) * Y))
    (hD : D = B / (2 * α * A) + b / (N - 1))
    (hD' : D' = -(B / (2 * α) * (A' / A ^ 2)) - b * (N' / (N - 1) ^ 2)) :
    B / (2 * (A - Z)) + C * Y / (2 * (1 + (N - 1) * Y)) ≤ -α * D' ∧
      Y * D / (Y + D) ≤ -D' := by
  have hA0 : 0 < A := by linarith
  have hAZ : 0 < A - Z := by linarith
  have hN1 : 0 < N - 1 := by linarith
  have hb0 : 0 ≤ b := by rcases hb with h | h <;> linarith
  have hden : 0 < 1 + (N - 1) * Y := by have := mul_pos hN1 hY0; linarith
  have := hα.ne'
  have := hA0.ne'
  have := hAZ.ne'
  have := hN1.ne'
  have := hden.ne'
  have eu : B / (2 * α) * (A' / A ^ 2) = B * (A + 1) / (2 * α * A * (A - Z)) := by
    rw [hA']
    field_simp <;> ring
  have ev : b * (N' / (N - 1) ^ 2) = b * N * Y / ((N - 1) * (1 + (N - 1) * Y)) := by
    rw [hN']
    field_simp <;> ring
  have hD'e : D' = -(B * (A + 1) / (2 * α * A * (A - Z))) -
      b * N * Y / ((N - 1) * (1 + (N - 1) * Y)) := by
    rw [hD', eu, ev]
  -- the two pieces of `-D'`
  have eXv : b * N * Y / ((N - 1) * (1 + (N - 1) * Y)) =
      b * Y / (1 + (N - 1) * Y) + b * Y / ((N - 1) * (1 + (N - 1) * Y)) := by
    field_simp <;> ring
  have hXv2 : 0 ≤ b * Y / ((N - 1) * (1 + (N - 1) * Y)) := by positivity
  refine ⟨?_, ?_⟩
  · have k1 : B / (2 * (A - Z)) ≤ α * (B * (A + 1) / (2 * α * A * (A - Z))) := by
      have e : α * (B * (A + 1) / (2 * α * A * (A - Z))) =
          B / (2 * (A - Z)) + B / (2 * A * (A - Z)) := by
        field_simp <;> ring
      rw [e]
      have : 0 ≤ B / (2 * A * (A - Z)) := by positivity
      linarith
    have k2 : C * Y / (2 * (1 + (N - 1) * Y)) ≤
        α * (b * N * Y / ((N - 1) * (1 + (N - 1) * Y))) := by
      have e2 : C * Y / (2 * (1 + (N - 1) * Y)) = C / 2 * (Y / (1 + (N - 1) * Y)) := by
        rw [← div_div]
        ring
      have e3 : b * Y / (1 + (N - 1) * Y) = b * (Y / (1 + (N - 1) * Y)) := by ring
      rw [eXv, e2, mul_add, e3]
      have h1 : C / 2 * (Y / (1 + (N - 1) * Y)) ≤ α * (b * (Y / (1 + (N - 1) * Y))) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : 0 ≤ α * (b * Y / ((N - 1) * (1 + (N - 1) * Y))) := by positivity
      linarith
    rw [hD'e]
    linarith
  · obtain ⟨u, hu⟩ : ∃ u, u = B / (2 * α * A) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = b / (N - 1) := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have hv0 : 0 ≤ v := by rw [hv]; positivity
    rw [← hu, ← hv] at hD
    -- `Yu/(Y+u) ≤ u ≤ B(A+1)/(2αA(A-Z))`
    have ku : Y * u / (Y + u) ≤ B * (A + 1) / (2 * α * A * (A - Z)) := by
      have h1 : Y * u / (Y + u) ≤ u := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg hu0 hu0]
      have e : B * (A + 1) / (2 * α * A * (A - Z)) =
          u + B * (Z + 1) / (2 * α * A * (A - Z)) := by
        rw [hu]
        field_simp <;> ring
      have h2 : 0 ≤ B * (Z + 1) / (2 * α * A * (A - Z)) := by
        have : 0 ≤ Z + 1 := by linarith
        positivity
      linarith
    -- `Yv/(Y+v) ≤ bNY/((N-1)(1+(N-1)Y))`
    have kv : Y * v / (Y + v) ≤ b * N * Y / ((N - 1) * (1 + (N - 1) * Y)) := by
      rw [eXv]
      rcases hb with h0 | h1
      · subst h0
        have : v = 0 := by rw [hv]; simp
        rw [this]
        simp
      · have := v_bound h1 hN hY0
        rw [← hv] at this
        linarith
    have hYu : 0 < Y + u := by linarith
    have hYv : 0 < Y + v := by linarith
    have s1 : Y * u / (Y + u + v) ≤ Y * u / (Y + u) :=
      div_le_div_of_nonneg_left (by positivity) hYu (by linarith)
    have s2 : Y * v / (Y + u + v) ≤ Y * v / (Y + v) :=
      div_le_div_of_nonneg_left (by positivity) hYv (by linarith)
    have eD : Y * D / (Y + D) = Y * u / (Y + u + v) + Y * v / (Y + u + v) := by
      rw [hD]
      ring
    rw [eD, hD'e]
    linarith

/-- **The Itô correction of `J^α`** (IG.tex 3630-3634), with `J = Y + D` and variance rate
`2Y²(1-Y)/β` of `Y`. -/
theorem Jalpha_identity {α β Y D d : ℝ} (hβ : β ≠ 0) (hJ : Y + D ≠ 0) :
    Y * ((2 / β - 1) * (1 - Y) - d) + (α - 1) * (2 * Y ^ 2 * (1 - Y) / β) / (2 * (Y + D)) =
      Y * (((1 + α) / β - 1) * (1 - Y) - d) + (1 - α) * Y * (1 - Y) * D / (β * (Y + D)) := by
  field_simp <;> ring

/-- **The drift of `Q^a (1/4 + J^α)`, divided by `Q^a`, is nonpositive** (IG.tex 3583-3639).

Here `μ` and `σ2` are the drift and variance rate of `Y` in the `s` clock (Itô for `H/(U+H)` with
`dU = -√κ dB + ((2+q)/U - p/V)dτ`, `dH/dτ = 2/(U+H) - 2/U`, `dτ/ds = U(U+H)/2`), `(log Q)' = Y`,
and `D'` is the `s`-derivative of `D` along `A' = A(A+1)/(A-Z)`, `N' = N(N-1)Y/(1+(N-1)Y)`. -/
theorem generator_le {κ U V H K p q r B C α b a Y Z A N A' N' D D' μ σ2 : ℝ}
    (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hU : 0 < U) (hV : 0 < V) (hH : 0 < H) (hKH : H < K)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : p ≤ B) (hq : r - C * U / (K + U) ≤ q)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hαd : α ≤ 4 / κ * ((2 + r) / 2) / 2)
    (hb : b = 0 ∨ 1 ≤ b) (hCb : C ≤ 2 * α * b)
    (hY : Y = H / (U + H)) (hZ : Z = U / H) (hA : A = (U + V) / H) (hN : N = K / H)
    (hA' : A' = A * (A + 1) / (A - Z)) (hN' : N' = N * (N - 1) * Y / (1 + (N - 1) * Y))
    (hD : D = B / (2 * α * A) + b / (N - 1))
    (hD' : D' = -(B / (2 * α) * (A' / A ^ 2)) - b * (N' / (N - 1) ^ 2))
    (hμ : μ = U * (U + H) / 2 * (-(H / (U + H) ^ 2) * ((2 + q) / U - p / V) +
        U / (U + H) ^ 2 * (2 / (U + H) - 2 / U) + κ / 2 * (2 * H / (U + H) ^ 3)))
    (hσ : σ2 = U * (U + H) / 2 * (κ * (H / (U + H) ^ 2) ^ 2))
    (ha : a * ((Y + D) ^ (1 - α) / 4 + (Y + D)) ≤ α * ((2 + r) / 2) / 2) :
    a * Y * (1 / 4 + (Y + D) ^ α) +
      α * (Y + D) ^ (α - 1) * (μ + D' + (α - 1) * σ2 / (2 * (Y + D))) ≤ 0 := by
  have hUH : 0 < U + H := by linarith
  have hY0 : 0 < Y := by rw [hY]; positivity
  have hY1 : Y ≤ 1 := by rw [hY, div_le_one hUH]; linarith
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hZA : Z < A := by
    rw [hZ, hA]
    exact div_lt_div_of_pos_right (by linarith) hH
  have hN1 : 1 < N := by rw [hN, one_lt_div hH]; exact hKH
  have hA0 : 0 < A := by linarith
  have hb0 : 0 ≤ b := by rcases hb with h | h <;> linarith
  have hD0 : 0 ≤ D := by
    have : 0 < N - 1 := by linarith
    rw [hD]
    positivity
  have hJ0 : 0 < Y + D := by linarith
  have hβ1 : 1 ≤ 4 / κ := by rw [le_div_iff₀ hκ]; linarith
  have hβne : (4 / κ : ℝ) ≠ 0 := by positivity
  obtain ⟨hE, hD'le⟩ := D_rates hα0 hB hb hCb hZ0 hZA hN1 hY0 hA' hN' hD hD'
  have h1 := Y_drift (p := p) (q := q) hκ hU hV hH
  rw [← hY, ← hZ, ← hA, ← hμ] at h1
  have h2 := Y_drift_le (β := 4 / κ) hU hV hH (by linarith : 0 < K) hB hC hp hq hY hZ hA hN
  have h3 := Y_var (κ := κ) hκ hU hH
  rw [← hY, ← hσ] at h3
  have h4 := drift_le (Y := Y) (D := D) (J := Y + D) (D' := D') (β := 4 / κ)
    (d := (2 + r) / 2) hY0.le hY1 hD0 hJ0 hα0.le hα1 hαd hβ1 hE hD'le
  have h5 := supermart_coeff (a := a) (α := α) (d := (2 + r) / 2) hJ0 ha
  have hid := Jalpha_identity (α := α) (d := (2 + r) / 2) hβne hJ0.ne' (Y := Y)
  have hin : μ + D' + (α - 1) * σ2 / (2 * (Y + D)) ≤ -((2 + r) / 2) * Y / 2 := by
    rw [h1, h3]
    linarith only [h2, h4, hid]
  have hc : 0 ≤ α * (Y + D) ^ (α - 1) := mul_nonneg hα0.le (Real.rpow_nonneg hJ0.le _)
  have h6 := mul_le_mul_of_nonneg_left hin hc
  have h7 := mul_nonpos_of_nonneg_of_nonpos hY0.le h5
  linarith only [h6, h7]

end IGBlueprint.Lib.N9_2Drift
