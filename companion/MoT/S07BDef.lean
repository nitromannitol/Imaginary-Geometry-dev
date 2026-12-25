import Mathlib

/-!
# Abstract Gaussian coupling: words

* `expProc m c` is the process `exp(i m_t - c_t/2)`.
* `GaussCoupling 𝓕 τ P X M C` collects the hypotheses of node 7.2: the mean `M_t(φ)` and the covariance `C_t(φ,ψ)`, which matter only
  up to the finite stopping time `τ`, and the terminal field `X(φ)`, which given `𝓕_τ` has the characteristic function of `N(M_τ, C_τ)`.

All path properties are asked almost surely only, and the filtration need not be complete.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S07B

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The process `exp(i m_t - c_t/2)`: the characteristic function at `1` of the normal law with mean `m_t` and variance `c_t`. -/
noncomputable def expProc (m c : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℂ :=
  fun t ω => Complex.exp (Complex.I * (m t ω : ℂ) - (c t ω : ℂ) / 2)

/-- **Hypotheses of the abstract Gaussian coupling** (node 7.2). `N` is a real vector space of tests, `τ` an almost surely finite
stopping time. `M φ t` is the mean and `C φ ψ t` the covariance at time `t`; `C` is bilinear, symmetric and nonnegative on the diagonal
(the quadratic form of the plan is `φ ↦ C φ φ`), `M` is linear, both almost surely at all times `t ≤ τ` and with continuous paths up to `τ`.
`exp(i M_{t∧τ}(φ) - C_{t∧τ}(φ,φ)/2)` is a martingale, and given `𝓕_τ` the variable `X φ` has the characteristic function
`exp(i M_τ(φ) - C_τ(φ,φ)/2)`; `X` is linear up to null sets. -/
structure GaussCoupling {N : Type*} [AddCommGroup N] [Module ℝ N] (𝓕 : Filtration ℝ≥0 mΩ) (τ : Ω → WithTop ℝ≥0) (P : Measure Ω)
    (X : N → Ω → ℝ) (M : N → ℝ≥0 → Ω → ℝ) (C : N → N → ℝ≥0 → Ω → ℝ) : Prop where
  /-- `τ` is a stopping time -/
  stop : IsStoppingTime 𝓕 τ
  /-- `τ` is finite -/
  finite : ∀ᵐ ω ∂P, τ ω ≠ ⊤
  /-- `M(φ)` is continuous up to `τ` -/
  contM : ∀ φ, ∀ᵐ ω ∂P, Continuous fun t => stoppedProcess (M φ) τ t ω
  /-- `C(φ,φ)` is continuous up to `τ` -/
  contC : ∀ φ, ∀ᵐ ω ∂P, Continuous fun t => stoppedProcess (C φ φ) τ t ω
  /-- `M` is linear -/
  linM : ∀ (a b : ℝ) (φ ψ : N), ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → M (a • φ + b • ψ) t ω = a * M φ t ω + b * M ψ t ω
  /-- `C` is symmetric -/
  symmC : ∀ φ ψ : N, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → C φ ψ t ω = C ψ φ t ω
  /-- `C` is linear in the first argument -/
  linC : ∀ (a b : ℝ) (φ ψ χ : N), ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
    C (a • φ + b • ψ) χ t ω = a * C φ χ t ω + b * C ψ χ t ω
  /-- `C` is nonnegative -/
  nonneg : ∀ φ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → 0 ≤ C φ φ t ω
  /-- the exponential process is a martingale up to `τ` -/
  mart : ∀ φ, Martingale (stoppedProcess (expProc (M φ) (C φ φ)) τ) 𝓕 P
  /-- `X(φ)` is a random variable -/
  measX : ∀ φ, AEMeasurable (X φ) P
  /-- `X` is linear -/
  linX : ∀ (a b : ℝ) (φ ψ : N), ∀ᵐ ω ∂P, X (a • φ + b • ψ) ω = a * X φ ω + b * X ψ ω
  /-- the conditional characteristic function at the terminal time -/
  terminal : ∀ φ, P[fun ω => Complex.exp (Complex.I * (X φ ω : ℂ)) | stop.measurableSpace] =ᵐ[P] stoppedValue (expProc (M φ) (C φ φ)) τ

end MoT.S07B
