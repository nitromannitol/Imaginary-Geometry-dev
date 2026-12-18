import IGBlueprint.Lib.N10_1Marks

/-!
# Node 10.1: the choice of the parameters and the bounds on the observable

IG.tex 3608-3642.

* `params`: for `0 < κ ≤ 4`, `r > -2`, `C ≥ 0` there are `α ∈ (0, 1]`, `b = 0 ∨ b ≥ 1` and
  `a > 0` with `α κ/4 ≤ d/2` (`d = (2+r)/2`), `C ≤ 2αb`, and
  `a (J^(1-α)/4 + J) ≤ α d/2` whenever `0 < J ≤ 5/4 + b`. These are the constant
  hypotheses of `itoGen_phi_le`.
* `phi_le`, `phi_ge`: `phi = Q^a (1/4 + J^α)` with `Q = exp(ℓ - log H)` lies between `Q^a/4` and
  `Qmax^a (1/4 + M^α)` when `Q ≤ Qmax` and `J ≤ M` (start at `σ₀`, Markov at level `u`).
-/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N10_1

/-- **The constants** (IG.tex 3608-3639). -/
theorem params {κ r C : ℝ} (hκ0 : 0 < κ) (hκ4 : κ ≤ 4) (hr : -2 < r) (hC : 0 ≤ C) :
    ∃ α a b d : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < a ∧ 1 ≤ b ∧ d = (2 + r) / 2 ∧ 0 < d ∧
      α * (κ / 4) ≤ d / 2 ∧ C ≤ 2 * α * b ∧
      ∀ J : ℝ, 0 < J → J ≤ 5 / 4 + b → a * (J ^ (1 - α) / 4 + J) ≤ α * d / 2 := by
  set d := (2 + r) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set α := min 1 (2 * d / κ) with hα
  have hα0 : 0 < α := lt_min one_pos (div_pos (by linarith) hκ0)
  have hα1 : α ≤ 1 := min_le_left _ _
  have hαd : α * (κ / 4) ≤ d / 2 := by
    have h := min_le_right 1 (2 * d / κ)
    rw [← hα] at h
    have h2 : α * κ ≤ 2 * d := by
      have := mul_le_mul_of_nonneg_right h hκ0.le
      rwa [div_mul_cancel₀ _ hκ0.ne'] at this
    linarith
  set b := max 1 (C / (2 * α)) with hb
  have hb1 : 1 ≤ b := le_max_left _ _
  have hCb : C ≤ 2 * α * b := by
    have h := le_max_right 1 (C / (2 * α))
    rw [← hb] at h
    have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 * α by linarith)
    rwa [mul_div_cancel₀ _ (by positivity : (2 * α : ℝ) ≠ 0)] at this
  set M := 5 / 4 + b with hM
  have hM0 : 0 < M := by linarith
  set S := M ^ (1 - α) / 4 + M with hS
  have hS0 : 0 < S := by
    have := Real.rpow_pos_of_pos hM0 (1 - α)
    positivity
  refine ⟨α, α * d / 2 / S, b, d, hα0, hα1, by positivity, hb1, rfl, hd0, hαd, hCb, ?_⟩
  intro J hJ hJM
  have h1 : J ^ (1 - α) ≤ M ^ (1 - α) :=
    Real.rpow_le_rpow hJ.le hJM (by linarith)
  have h2 : J ^ (1 - α) / 4 + J ≤ S := by
    rw [hS]
    linarith
  calc α * d / 2 / S * (J ^ (1 - α) / 4 + J) ≤ α * d / 2 / S * S :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = α * d / 2 := div_mul_cancel₀ _ hS0.ne'

/-- **Upper bound for the observable**: `Q^a (1/4 + J^α) ≤ Qmax^a (1/4 + M^α)`. -/
theorem phi_le {a α Q Qmax J M : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α) (hQ : 0 ≤ Q)
    (hQm : Q ≤ Qmax) (hJ : 0 ≤ J) (hJM : J ≤ M) :
    Q ^ a * (1 / 4 + J ^ α) ≤ Qmax ^ a * (1 / 4 + M ^ α) := by
  have h1 : Q ^ a ≤ Qmax ^ a := Real.rpow_le_rpow hQ hQm ha
  have h2 : J ^ α ≤ M ^ α := Real.rpow_le_rpow hJ hJM hα
  have h3 : 0 ≤ Q ^ a := Real.rpow_nonneg hQ a
  have h4 : 0 ≤ J ^ α := Real.rpow_nonneg hJ α
  have h5 : 0 ≤ Qmax ^ a := h3.trans h1
  calc Q ^ a * (1 / 4 + J ^ α) ≤ Qmax ^ a * (1 / 4 + J ^ α) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
    _ ≤ Qmax ^ a * (1 / 4 + M ^ α) := mul_le_mul_of_nonneg_left (by linarith) h5

/-- **Lower bound for the observable**: `u^a/4 ≤ Q^a (1/4 + J^α)` when `u ≤ Q`. -/
theorem phi_ge {a α Q u J : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (huQ : u ≤ Q) (hJ : 0 ≤ J) :
    u ^ a / 4 ≤ Q ^ a * (1 / 4 + J ^ α) := by
  have h1 : u ^ a ≤ Q ^ a := Real.rpow_le_rpow hu huQ ha
  have h4 : 0 ≤ J ^ α := Real.rpow_nonneg hJ α
  have h3 : 0 ≤ Q ^ a := (Real.rpow_nonneg hu a).trans h1
  nlinarith [mul_nonneg h3 h4]

/-- `cE = Q^a` with `Q = exp(ℓ - log H)`. -/
theorem cE_eq {nL nR : ℕ} (K : CapObs nL nR) (z : Pt nL nR) :
    cE K z = Real.exp (z.1.2 - Real.log (cH K z)) ^ K.a := by
  unfold cE
  rw [← Real.exp_mul, mul_comm]

end IGBlueprint.Lib.N10_1
