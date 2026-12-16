import IGBlueprint.S09

/-!
# Node 10.1: the deterministic part of the printed proof

The proof of the protected-shore lemma (IG.tex 3573-3646), run with right cumulatives at least
`r > -2` up to `2x` and `r - C` beyond (IG.tex 4136-4140), in the clock `s = -log H`:

* the rate identities of the real equations: `dτ/ds = U(U+H)/2`, `(log Q)' = Y`,
  `A' = A(A+1)/(A-Z) ≥ A+1`, `N' = N(N-1)Y/(1+(N-1)Y) ≥ 0` (`dtau_ds`, `logQ_rate`, `A_rate`,
  `N_rate`, `A_rate_ge`, `N_rate_nonneg`);
* the drift of `J^α` divided by `αJ^{α-1}` is at most `-dY/2` (`J_drift_le`);
* `J ≤ 5/4 + b` from `s = log(2 + 2B/α)` on (`J_le`), and the choice of `a` (`exists_exponent`);
* `Q^a (1/4 + J^α)` has nonpositive drift (`supermart_drift`);
* assembly: the tail bound `P{approach within 1/(4u)} ≤ C' u^{-a}` for `u > 2` gives `CapPower`
  with constant `C' 4^a` (`capPower_of_tail`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N10_1

open IGBlueprint

/-! ### Rate identities in the clock `s = -log H` -/

/-- `dH/dτ = 2/(U+H) - 2/U`, so `dτ/ds = -H/(dH/dτ) = U(U+H)/2`. -/
theorem dtau_ds {U H : ℝ} (hU : 0 < U) (hH : 0 < H) :
    -H / (2 / (U + H) - 2 / U) = U * (U + H) / 2 := by
  have hUH : 0 < U + H := by linarith
  have hne : 2 / (U + H) - 2 / U ≠ 0 := by
    rw [div_sub_div _ _ hUH.ne' hU.ne']
    exact div_ne_zero (fun h0 => by linarith) (by positivity)
  rw [div_eq_iff hne]
  have := hU.ne'
  have := hUH.ne'
  field_simp <;> ring

/-- `(log Q)' = Y` with `Q = g'(1)/H`, `d log g'(1)/dτ = -2/(U+H)^2`, `Y = 1/(1+U/H)`. -/
theorem logQ_rate {U H : ℝ} (hU : 0 < U) (hH : 0 < H) :
    (-2 / (U + H) ^ 2 - (2 / (U + H) - 2 / U) / H) * (U * (U + H) / 2) = 1 / (1 + U / H) := by
  have hUH : 0 < U + H := by linarith
  have := hU.ne'
  have := hH.ne'
  have := hUH.ne'
  have : H + U ≠ 0 := by positivity
  field_simp <;> ring

/-- `A = (U+V)/H` with `d(U+V)/dτ = 2/U + 2/V`: `A' = A(A+1)/(A-Z)`, `Z = U/H`. -/
theorem A_rate {U V H : ℝ} (hU : 0 < U) (hV : 0 < V) (hH : 0 < H) :
    ((2 / U + 2 / V) / H - (U + V) * (2 / (U + H) - 2 / U) / H ^ 2) * (U * (U + H) / 2) =
      (U + V) / H * ((U + V) / H + 1) / ((U + V) / H - U / H) := by
  have hUH : 0 < U + H := by linarith
  have h1 : (U + V) / H - U / H = V / H := by ring
  rw [h1]
  have := hU.ne'
  have := hV.ne'
  have := hH.ne'
  have := hUH.ne'
  field_simp <;> ring

/-- `N = K/H`, `K = g(2) - R`, `dK/dτ = 2/(K+U) - 2/U`: `N' = N(N-1)Y/(1+(N-1)Y)`. -/
theorem N_rate {U K H : ℝ} (hU : 0 < U) (hK : 0 < K) (hH : 0 < H) :
    ((2 / (K + U) - 2 / U) / H - K * (2 / (U + H) - 2 / U) / H ^ 2) * (U * (U + H) / 2) =
      K / H * (K / H - 1) * (1 / (1 + U / H)) / (1 + (K / H - 1) * (1 / (1 + U / H))) := by
  have hUH : 0 < U + H := by linarith
  have hKU : 0 < K + U := by linarith
  have := hU.ne'
  have := hK.ne'
  have := hH.ne'
  have := hUH.ne'
  have := hKU.ne'
  have : H + U ≠ 0 := by positivity
  have h1 : 1 + (K / H - 1) * (1 / (1 + U / H)) = (K + U) / (U + H) := by
    field_simp <;> ring
  rw [h1]
  field_simp <;> ring

/-- `A' ≥ A + 1` since `0 ≤ Z < A`. -/
theorem A_rate_ge {A Z : ℝ} (hZ : 0 ≤ Z) (hZA : Z < A) : A + 1 ≤ A * (A + 1) / (A - Z) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- `N' ≥ 0` for `N ≥ 1`, `0 < Y ≤ 1`. -/
theorem N_rate_nonneg {N Y : ℝ} (hN : 1 ≤ N) (hY : 0 < Y) :
    0 ≤ N * (N - 1) * Y / (1 + (N - 1) * Y) := by
  have h1 : 0 ≤ N - 1 := by linarith
  have h2 : 0 < 1 + (N - 1) * Y := by nlinarith
  positivity

/-! ### The Lyapunov drift -/

/-- **The drift of `J^α`** (IG.tex 3630-3635), divided by `αJ^{α-1}`, with `J = Y + D`:
if `E ≤ -αD'` and `-D' ≥ YD/J`, then it is at most `-dY/2`. -/
theorem J_drift_le {β d α Y D D' E : ℝ} (hβ : 1 ≤ β) (hd : 0 < d) (hα0 : 0 < α) (hα : α ≤ 1 / 2)
    (hαd : α ≤ β * d / 2) (hY0 : 0 < Y) (hY1 : Y ≤ 1) (hD : 0 ≤ D) (hE : E ≤ -α * D')
    (hD' : D' ≤ -(Y * D / (Y + D))) :
    Y * (((1 + α) / β - 1) * (1 - Y) - d) + E + D' +
        (1 - α) * Y * (1 - Y) * D / (β * (Y + D)) ≤ -(d * Y / 2) := by
  have hJ : 0 < Y + D := by linarith
  have hβ0 : 0 < β := by linarith
  set P := Y * D / (Y + D) with hPdef
  have hP : 0 ≤ P := by positivity
  have h1 : E + D' ≤ -(1 - α) * P := by
    have := mul_le_mul_of_nonneg_left hD' (show (0 : ℝ) ≤ 1 - α by linarith)
    nlinarith
  have h2 : (1 - α) * Y * (1 - Y) * D / (β * (Y + D)) = (1 - α) * ((1 - Y) / β) * P := by
    rw [hPdef]
    have := hβ0.ne'
    have := hJ.ne'
    field_simp <;> ring
  have h3 : (1 - α) * ((1 - Y) / β) * P ≤ (1 - α) * P := by
    have hq : (1 - Y) / β ≤ 1 := (div_le_one hβ0).2 (by linarith)
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq hP)
      (show (0 : ℝ) ≤ 1 - α by linarith)
    linarith
  have hX : (1 + α) / β - 1 ≤ d / 2 := by
    rw [div_sub_one hβ0.ne', div_le_iff₀ hβ0]
    nlinarith
  have h4 : ((1 + α) / β - 1) * (1 - Y) ≤ d / 2 := by
    rcases le_or_gt 0 ((1 + α) / β - 1) with h | h
    · have := mul_le_mul_of_nonneg_left (show 1 - Y ≤ 1 by linarith) h
      linarith
    · have : ((1 + α) / β - 1) * (1 - Y) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h.le (by linarith)
      linarith
  have h5 : Y * (((1 + α) / β - 1) * (1 - Y) - d) ≤ Y * (d / 2 - d) :=
    mul_le_mul_of_nonneg_left (by linarith) hY0.le
  rw [h2]
  linarith

/-- **`J ≤ 5/4 + b`** (IG.tex 3637) once `A ≥ 1 + 2B/α` (`s ≥ log(2 + 2B/α)`), `N ≥ 2`, `Y ≤ 1`. -/
theorem J_le {B α b A N Y : ℝ} (hB : 0 ≤ B) (hα : 0 < α) (hb : 0 ≤ b) (hA : 1 + 2 * B / α ≤ A)
    (hN : 2 ≤ N) (hY : Y ≤ 1) : Y + (B / (2 * α * A) + b / (N - 1)) ≤ 5 / 4 + b := by
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hαA : α + 2 * B ≤ α * A := by
    have h := mul_le_mul_of_nonneg_left hA hα.le
    have e : α * (1 + 2 * B / α) = α + 2 * B := by
      have := hα.ne'
      field_simp <;> ring
    rw [e] at h
    exact h
  have h1 : B / (2 * α * A) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 : b / (N - 1) ≤ b := div_le_self hb (by linarith)
  linarith

/-- **The exponent** (IG.tex 3638-3639): some `a > 0` has `a(J^{1-α}/4 + J) ≤ αd/2` for all
`0 < J ≤ K`. -/
theorem exists_exponent {α d K : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hd : 0 < d) (hK : 0 < K) :
    ∃ a : ℝ, 0 < a ∧ ∀ J : ℝ, 0 < J → J ≤ K → a * (J ^ (1 - α) / 4 + J) ≤ α * d / 2 := by
  have hS : 0 < K ^ (1 - α) / 4 + K := by
    have := Real.rpow_nonneg hK.le (1 - α)
    positivity
  refine ⟨α * d / 2 / (K ^ (1 - α) / 4 + K), by positivity, fun J hJ hJK => ?_⟩
  have h1 : J ^ (1 - α) ≤ K ^ (1 - α) := Real.rpow_le_rpow hJ.le hJK (by linarith)
  have h2 : J ^ (1 - α) / 4 + J ≤ K ^ (1 - α) / 4 + K := by linarith
  calc α * d / 2 / (K ^ (1 - α) / 4 + K) * (J ^ (1 - α) / 4 + J)
        ≤ α * d / 2 / (K ^ (1 - α) / 4 + K) * (K ^ (1 - α) / 4 + K) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = α * d / 2 := div_mul_cancel₀ _ hS.ne'

/-- **The supermartingale drift** (IG.tex 3638): with `(log Q)' = Y` and the drift of `J^α` at most
`αJ^{α-1}(-dY/2)`, the drift of `Q^a(1/4 + J^α)` divided by `Q^a` is nonpositive. -/
theorem supermart_drift {a α d J Y : ℝ} (hJ : 0 < J) (hY : 0 ≤ Y)
    (ha : a * (J ^ (1 - α) / 4 + J) ≤ α * d / 2) :
    a * Y * (1 / 4 + J ^ α) + α * J ^ (α - 1) * (-(d * Y / 2)) ≤ 0 := by
  have h1 : J ^ (α - 1) * J ^ (1 - α) = 1 := by
    rw [← Real.rpow_add hJ, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero]
  have h2 : J ^ (α - 1) * J = J ^ α := by
    rw [← Real.rpow_add_one hJ.ne', sub_add_cancel]
  have he : 1 / 4 + J ^ α = J ^ (α - 1) * (J ^ (1 - α) / 4 + J) := by
    rw [mul_add, ← mul_div_assoc, h1, h2]
  have hp : 0 ≤ Y * J ^ (α - 1) := mul_nonneg hY (Real.rpow_nonneg hJ.le _)
  have h3 := mul_le_mul_of_nonneg_left ha hp
  rw [he]
  nlinarith

/-! ### Assembly -/

/-- **`CapPower` from the tail bound.** If the probability of approaching `x` within
`|x|/(4u)` is at most `C' u^{-a}` for every `u > 2`, then `CapPower` holds with `C = C' 4^a`
(`h = 1/(4u)`, and `h < 1/8` means `u > 2`). -/
theorem capPower_of_tail {k B r m a C' : ℝ} (ha : 0 < a) (hC' : 0 < C')
    (htail : ∀ w : Word, w.ready → (∀ z, 0 ≤ z → w.cum .left z ≤ B) → ∀ x : ℝ, 0 < x →
      (∀ z ∈ Ico 0 (2 * x), r ≤ w.cum .right z) → (∀ z, 2 * x ≤ z → m ≤ w.cum .right z) →
      ∀ u : ℝ, 2 < u → (chordal k w).real (approaches x (1 / (4 * u))) ≤ C' * u ^ (-a)) :
    CapPower k B r m a (C' * 4 ^ a) := by
  intro w hw hL x hx hr hm h hh
  have hh0 : 0 < h := hh.1
  have hu : 2 < 1 / (4 * h) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [hh.2]
  have h1 := htail w hw hL x hx hr hm (1 / (4 * h)) hu
  have e1 : 1 / (4 * (1 / (4 * h))) = h := by field_simp
  have e2 : (1 / (4 * h)) ^ (-a) = 4 ^ a * h ^ a := by
    rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      Real.mul_rpow (by norm_num) hh0.le]
  rw [e1, e2] at h1
  exact h1.trans (le_of_eq (by ring))

end IGBlueprint.Lib.N10_1
