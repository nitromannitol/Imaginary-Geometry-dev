import IGBlueprint.Lib.N10_1Lyap

/-!
# Node 10.1: the rates in raw coordinates and the assembled generator bound

Raw coordinates (IG.tex 3578-3592, with `x = 1`): the driver `W`, the right and left opening
images `R`, `L`, the images `P₁ = g(1)`, `P₂ = g(2)` and `ℓ = log g'(1)`. Put `U = R - W`,
`V = W - L`, `H = P₁ - R`. The variables of the proof are

`Y = H/(P₁ - W)`, `Z = U/H`, `A = (R - L)/H`, `N = (P₂ - R)/H`, `log Q = ℓ - log H`.

Only `Y` depends on `W`. In half-plane time `τ`: `dR = 2/U`, `dL = -2/V`, `dPᵢ = 2/(Pᵢ - W)`,
`dℓ = -2/(P₁ - W)²`, and `dW = √κ dB + (-q/U + p/V)`. The clock `s = -log H` has
`ds/dτ = 2/(U(U+H))`.

* `rate_Y`, `var_Y`: the `τ`-generator of `Y` times `U(U+H)/2` is the drift of IG.tex 3612-3613,
  and its variance rate becomes `2Y²(1-Y)/β` (IG.tex 3610).
* `rate_A`, `rate_N`, `rate_logQ`: the real equations of IG.tex 3600-3602.
* `gen_le`: the assembled bound. The drift of `Q^a (1/4 + J^α)` (divided by `Q^a`, in the clock
  `s`) is nonpositive (IG.tex 3608-3639).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N10_1

/-- **The drift of `Y`** (IG.tex 3612-3613). With `Y = (P₁ - R)/(P₁ - W)` and `ib = κ/4`, the
`τ`-generator `∂_W Y · dW + ∂_R Y · 2/U + ∂_{P₁} Y · 2/(P₁ - W) + (κ/2) ∂²_W Y`, times
`U (U + H)/2`, is `Y [(2 ib - 1)(1 - Y) - (2 + q)/2 + p Z/(2 (A - Z))]`. -/
theorem rate_Y {W R L P₁ ib q p : ℝ} (hU : 0 < R - W) (hH : 0 < P₁ - R) (hV : 0 < W - L) :
    ((P₁ - R) / (P₁ - W) ^ 2 * (-q / (R - W) + p / (W - L)) +
        -1 / (P₁ - W) * (2 / (R - W)) + (R - W) / (P₁ - W) ^ 2 * (2 / (P₁ - W)) +
        1 / 2 * (4 * ib) * (2 * (P₁ - R) / (P₁ - W) ^ 3)) *
      ((R - W) * (P₁ - W) / 2) =
    (P₁ - R) / (P₁ - W) * ((2 * ib - 1) * (1 - (P₁ - R) / (P₁ - W)) - (2 + q) / 2 +
      p * ((R - W) / (P₁ - R)) / (2 * ((R - L) / (P₁ - R) - (R - W) / (P₁ - R)))) := by
  have h1 : R - W ≠ 0 := hU.ne'
  have h2 : P₁ - R ≠ 0 := hH.ne'
  have h3 : W - L ≠ 0 := hV.ne'
  have h4 : P₁ - W ≠ 0 := by linarith
  have h5 : (R - L) / (P₁ - R) - (R - W) / (P₁ - R) = (W - L) / (P₁ - R) := by ring
  rw [h5]
  field_simp
  ring

/-- **The variance of `Y`** (IG.tex 3610): `κ (∂_W Y)² · U (U + H)/2 = 2 Y² (1 - Y) ib`. -/
theorem var_Y {W R P₁ ib : ℝ} (hU : 0 < R - W) (hH : 0 < P₁ - R) :
    4 * ib * ((P₁ - R) / (P₁ - W) ^ 2) ^ 2 * ((R - W) * (P₁ - W) / 2) =
      2 * ((P₁ - R) / (P₁ - W)) ^ 2 * (1 - (P₁ - R) / (P₁ - W)) * ib := by
  have h4 : P₁ - W ≠ 0 := by linarith
  field_simp
  ring

/-- **The rate of `A`** (IG.tex 3601): `A = (R - L)/(P₁ - R)` has `A' = A (A + 1)/(A - Z)`. -/
theorem rate_A {W R L P₁ : ℝ} (hU : 0 < R - W) (hH : 0 < P₁ - R) (hV : 0 < W - L) :
    ((P₁ - L) / (P₁ - R) ^ 2 * (2 / (R - W)) + -1 / (P₁ - R) * (2 / (L - W)) +
        -(R - L) / (P₁ - R) ^ 2 * (2 / (P₁ - W))) * ((R - W) * (P₁ - W) / 2) =
      (R - L) / (P₁ - R) * ((R - L) / (P₁ - R) + 1) /
        ((R - L) / (P₁ - R) - (R - W) / (P₁ - R)) := by
  have h1 : R - W ≠ 0 := hU.ne'
  have h2 : P₁ - R ≠ 0 := hH.ne'
  have h3 : W - L ≠ 0 := hV.ne'
  have h3' : L - W ≠ 0 := by intro h; apply h3; linarith
  have h4 : P₁ - W ≠ 0 := by linarith
  have h5 : (R - L) / (P₁ - R) - (R - W) / (P₁ - R) = (W - L) / (P₁ - R) := by ring
  rw [h5]
  field_simp
  ring

/-- **The rate of `N`** (IG.tex 3602): `N = (P₂ - R)/(P₁ - R)` has
`N' = N (N - 1) Y/(1 + (N - 1) Y)`. -/
theorem rate_N {W R P₁ P₂ : ℝ} (hU : 0 < R - W) (hH : 0 < P₁ - R) (h2 : 0 < P₂ - W) :
    (1 / (P₁ - R) * (2 / (P₂ - W)) + (P₂ - P₁) / (P₁ - R) ^ 2 * (2 / (R - W)) +
        -(P₂ - R) / (P₁ - R) ^ 2 * (2 / (P₁ - W))) * ((R - W) * (P₁ - W) / 2) =
      (P₂ - R) / (P₁ - R) * ((P₂ - R) / (P₁ - R) - 1) * ((P₁ - R) / (P₁ - W)) /
        (1 + ((P₂ - R) / (P₁ - R) - 1) * ((P₁ - R) / (P₁ - W))) := by
  have h1 : R - W ≠ 0 := hU.ne'
  have hH' : P₁ - R ≠ 0 := hH.ne'
  have h2' : P₂ - W ≠ 0 := h2.ne'
  have h4 : P₁ - W ≠ 0 := by linarith
  have h5 : 1 + ((P₂ - R) / (P₁ - R) - 1) * ((P₁ - R) / (P₁ - W)) = (P₂ - W) / (P₁ - W) := by
    field_simp
    ring
  rw [h5]
  field_simp
  ring

/-- **The rate of `log Q`** (IG.tex 3601): `(log Q)' = Y`. -/
theorem rate_logQ {W R P₁ : ℝ} (hU : 0 < R - W) (hH : 0 < P₁ - R) :
    (-2 / (P₁ - W) ^ 2 - (2 / (P₁ - W) - 2 / (R - W)) / (P₁ - R)) * ((R - W) * (P₁ - W) / 2) =
      (P₁ - R) / (P₁ - W) := by
  have h1 : R - W ≠ 0 := hU.ne'
  have h2 : P₁ - R ≠ 0 := hH.ne'
  have h4 : P₁ - W ≠ 0 := by linarith
  field_simp
  ring

/-- **The assembled generator bound** (IG.tex 3608-3639), in the clock `s`. Let
`D = B/(2αA) + b/(N-1)`, `J = Y + D` and `D' = -(B A'/(2αA²) + b N'/(N-1)²)` with the real
equations for `A'`, `N'`. If `a (J^(1-α)/4 + J) ≤ α d/2`, the drift of `Q^a (1/4 + J^α)` divided
by `Q^a` is nonpositive:
`a Y (1/4 + J^α) + α J^(α-1) (μ_Y + D') + (1/2) α (α-1) J^(α-2) σ² ≤ 0`. -/
theorem gen_le {a α ib d r C B b Y Z A N p q : ℝ} (hib0 : 0 ≤ ib) (hib1 : ib ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hαd : α * ib ≤ d / 2) (hd : d = (2 + r) / 2) (hd0 : 0 ≤ d)
    (hZ : 0 ≤ Z) (hYZ : Y * (1 + Z) = 1) (hAZ : Z < A) (hN : 1 < N) (hp : p ≤ B) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hq : r - C * (Z / (N + Z)) ≤ q) (hb : b = 0 ∨ 1 ≤ b) (hCb : C ≤ 2 * α * b)
    (ha : a * ((Y + (B / (2 * α * A) + b / (N - 1))) ^ (1 - α) / 4 +
      (Y + (B / (2 * α * A) + b / (N - 1)))) ≤ α * d / 2) :
    a * Y * (1 / 4 + (Y + (B / (2 * α * A) + b / (N - 1))) ^ α) +
      α * (Y + (B / (2 * α * A) + b / (N - 1))) ^ (α - 1) *
        (Y * ((2 * ib - 1) * (1 - Y) - (2 + q) / 2 + p * Z / (2 * (A - Z))) +
          -(B * (A * (A + 1) / (A - Z)) / (2 * α * A ^ 2) +
            b * (N * (N - 1) * Y / (1 + (N - 1) * Y)) / (N - 1) ^ 2)) +
      1 / 2 * α * (α - 1) * (Y + (B / (2 * α * A) + b / (N - 1))) ^ (α - 2) *
        (2 * Y ^ 2 * (1 - Y) * ib) ≤ 0 := by
  have hY0 : 0 < Y := by nlinarith
  have hY1 : Y ≤ 1 := by nlinarith
  have hA : 0 < A := lt_of_le_of_lt hZ hAZ
  have hb0 : 0 ≤ b := by rcases hb with h | h <;> linarith
  set D := B / (2 * α * A) + b / (N - 1) with hDdef
  have hD0 : 0 ≤ D :=
    add_nonneg (div_nonneg hB (by positivity)) (div_nonneg hb0 (by linarith))
  have hJ : 0 < Y + D := by linarith
  set D' := -(B * (A * (A + 1) / (A - Z)) / (2 * α * A ^ 2) +
    b * (N * (N - 1) * Y / (1 + (N - 1) * Y)) / (N - 1) ^ 2) with hD'def
  obtain ⟨hE, hDD⟩ := drift_D (C := C) (Z := Z) hα0 hB hb hCb hA hZ hAZ hN hY0 rfl rfl
  have hY := drift_Y_le (ib := ib) hZ hYZ hAZ hN.le hp hB hC hq
  have hJl := drift_J_le (E := B / (2 * (A - Z)) + C * Y / (2 * (1 + (N - 1) * Y))) (D' := D')
    hib0 hib1 hα0.le hα1 hαd hd0 hY0.le hY1 hD0 hJ (by rw [hD'def]; linarith)
    (by rw [hD'def]; linarith)
  set μ := Y * ((2 * ib - 1) * (1 - Y) - (2 + q) / 2 + p * Z / (2 * (A - Z))) with hμ
  set σ2 := 2 * Y ^ 2 * (1 - Y) * ib with hσ2
  have hbound : μ + D' - (1 - α) * σ2 / (2 * (Y + D)) ≤ -d * Y / 2 := by
    rw [hd] at hJl ⊢
    linarith
  have hJ2 : (Y + D) ^ (α - 2) = (Y + D) ^ (α - 1) / (Y + D) := by
    rw [show α - 2 = (α - 1) - 1 by ring]
    exact Real.rpow_sub_one hJ.ne' (α - 1)
  rw [hJ2]
  have hK : 0 ≤ (Y + D) ^ (α - 1) := (Real.rpow_pos_of_pos hJ _).le
  have key : α * (Y + D) ^ (α - 1) * (μ + D') +
      1 / 2 * α * (α - 1) * ((Y + D) ^ (α - 1) / (Y + D)) * σ2 =
      α * (Y + D) ^ (α - 1) * (μ + D' - (1 - α) * σ2 / (2 * (Y + D))) := by
    field_simp
    ring
  have hG : α * (Y + D) ^ (α - 1) * (μ + D' - (1 - α) * σ2 / (2 * (Y + D))) ≤
      α * (Y + D) ^ (α - 1) * (-d * Y / 2) :=
    mul_le_mul_of_nonneg_left hbound (mul_nonneg hα0.le hK)
  have := super_drift_le hJ hY0.le ha hG
  rw [add_assoc, key]
  exact this

end IGBlueprint.Lib.N10_1
