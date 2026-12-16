import IGBlueprint.Lib.NmGen

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # The exponential Lyapunov observable of the gap

For the gap `X = a + e b` (finite-variation part `a`, Brownian motion `b`), a time coordinate `τ`,
a side `s = ±1` and constants `θ, λ, A`, the observable `Φ = e^{θτ} (A - e^{λ s X})` has
generator `e^{θτ} (θ τ' (A - E) - λ s a' E - (λ s e)² E / 2)` with `E = e^{λ s X}`
(`itoGen_lyΦ`). If `s a' + λ e² / 2 ≥ 1`, `E ≥ e^{-2πλ}`, `θ A ≤ λ e^{-2πλ}` and `τ' = 1`,
this is `≤ 0` (`itoGen_lyΦ_le`). -/

namespace IGBlueprint.Lib.LbGen

open InteractingSLE

/-- The exponential Lyapunov observable on `((a, τ), b)`. -/
def lyΦ (θ lam s A e : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  Real.exp (θ * p.1.2) * (A - Real.exp (lam * s * (p.1.1 + e * p.2)))

theorem contDiff_lyΦ (θ lam s A e : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (lyΦ θ lam s A e) := by
  unfold lyΦ
  have h1 : ContDiff ℝ n (fun p : (ℝ × ℝ) × ℝ => θ * p.1.2) := by fun_prop
  have h2 : ContDiff ℝ n (fun p : (ℝ × ℝ) × ℝ => lam * s * (p.1.1 + e * p.2)) := by fun_prop
  exact (Real.contDiff_exp.comp h1).mul (contDiff_const.sub (Real.contDiff_exp.comp h2))

/-- **The generator of the exponential observable.** -/
theorem itoGen_lyΦ (θ lam s A e : ℝ) (a τ b va vτ : ℝ) :
    Ito.itoGen (lyΦ θ lam s A e) ((a, τ), b) (va, vτ) =
      Real.exp (θ * τ) * (θ * vτ * (A - Real.exp (lam * s * (a + e * b))) -
        lam * s * va * Real.exp (lam * s * (a + e * b)) -
        (lam * s * e) ^ 2 / 2 * Real.exp (lam * s * (a + e * b))) := by
  have hH2 : ContDiffAt ℝ 2 (lyΦ θ lam s A e) ((a, τ), b) := (contDiff_lyΦ θ lam s A e).contDiffAt
  have hfst : Ito.partialFst (lyΦ θ lam s A e) ((a, τ), b) (va, vτ) =
      θ * vτ * Real.exp (θ * τ) * (A - Real.exp (lam * s * (a + e * b))) +
        Real.exp (θ * τ) * (-(Real.exp (lam * s * (a + e * b)) * (lam * s * va))) := by
    refine Ito.partialFst_eq_of_hasDerivAt (hH2.differentiableAt (by norm_num)) ?_
    have hτ : HasDerivAt (fun t : ℝ => θ * (τ + t * vτ)) (θ * vτ) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const vτ).const_add τ).const_mul θ
      simpa using this
    have ha : HasDerivAt (fun t : ℝ => lam * s * (a + t * va + e * b)) (lam * s * va) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const va).const_add a).add_const (e * b)).const_mul
        (lam * s)
      simpa using this
    have h := (hτ.exp).mul ((ha.exp).const_sub A)
    have e1 : (fun t : ℝ => lyΦ θ lam s A e ((((a, τ), b) : (ℝ × ℝ) × ℝ).1 + t • (va, vτ),
        (((a, τ), b) : (ℝ × ℝ) × ℝ).2)) =
        fun t => Real.exp (θ * (τ + t * vτ)) * (A - Real.exp (lam * s * (a + t * va + e * b))) := by
      funext t
      simp only [lyΦ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rw [e1]
    refine h.congr_deriv ?_
    simp only [zero_mul, add_zero]
    ring
  have hsnd : ∀ᶠ y in 𝓝 b, Ito.partialSnd (lyΦ θ lam s A e) ((a, τ), y) =
      -(Real.exp (θ * τ) * (Real.exp (lam * s * (a + e * y)) * (lam * s * e))) := by
    filter_upwards with y
    refine Ito.partialSnd_eq_of_hasDerivAt
      ((contDiff_lyΦ θ lam s A e (n := 1)).contDiffAt.differentiableAt (by norm_num)) ?_
    have hg : HasDerivAt (fun y' : ℝ => lam * s * (a + e * y')) (lam * s * (e * 1)) y :=
      (((hasDerivAt_id y).const_mul e).const_add a).const_mul (lam * s)
    have h := ((hg.exp).const_sub A).const_mul (Real.exp (θ * τ))
    refine h.congr_deriv ?_
    ring
  have hss : Ito.partialSndSnd (lyΦ θ lam s A e) ((a, τ), b) =
      -(Real.exp (θ * τ) * (Real.exp (lam * s * (a + e * b)) * (lam * s * e) * (lam * s * e))) := by
    refine Ito.partialSndSnd_eq_of_hasDerivAt hH2 hsnd ?_
    have hg : HasDerivAt (fun y' : ℝ => lam * s * (a + e * y')) (lam * s * (e * 1)) b :=
      (((hasDerivAt_id b).const_mul e).const_add a).const_mul (lam * s)
    have h := (((hg.exp).mul_const (lam * s * e)).const_mul (Real.exp (θ * τ))).neg
    refine h.congr_deriv ?_
    ring
  rw [Ito.itoGen, hfst, hss]
  ring

/-- **The exponential observable is a supersolution.** -/
theorem itoGen_lyΦ_le {θ lam s A e a τ b D : ℝ} (hs : s = 1 ∨ s = -1) (hlam : 0 < lam)
    (hD : 1 ≤ s * D + lam * e ^ 2 / 2)
    (hE : Real.exp (-(2 * π * lam)) ≤ Real.exp (lam * s * (a + e * b)))
    (hθ : 0 ≤ θ) (hθA : θ * A ≤ lam * Real.exp (-(2 * π * lam))) :
    Ito.itoGen (lyΦ θ lam s A e) ((a, τ), b) (D, 1) ≤ 0 := by
  rw [itoGen_lyΦ]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  set E := Real.exp (lam * s * (a + e * b))
  have hE0 : 0 < E := Real.exp_pos _
  have key : θ * 1 * (A - E) - lam * s * D * E - (lam * s * e) ^ 2 / 2 * E ≤ 0 := by
    have e1 : (lam * s * e) ^ 2 / 2 * E = lam * (lam * e ^ 2 / 2) * E := by
      rw [show (lam * s * e) ^ 2 = lam ^ 2 * s ^ 2 * e ^ 2 by ring, hs2]; ring
    rw [e1]
    have h1 : lam * E ≤ lam * (s * D + lam * e ^ 2 / 2) * E := by
      have := mul_le_mul_of_nonneg_left hD (le_of_lt (mul_pos hlam hE0))
      linarith
    have h2 : θ * E ≥ 0 := mul_nonneg hθ hE0.le
    have h3 : lam * Real.exp (-(2 * π * lam)) ≤ lam * E := mul_le_mul_of_nonneg_left hE hlam.le
    nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le key

end IGBlueprint.Lib.LbGen
