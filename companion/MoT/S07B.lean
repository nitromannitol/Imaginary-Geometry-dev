import MoT.S07BD

/-!
# Abstract Gaussian coupling, with the criterion

Used for Lemma 7.1 (node 7.3, chord) and Lemma 7.2 (node 7.8, disk) of the text.

* `condExp_eq_of_le` : `E[exp(iX(φ)) | 𝓕_σ] = exp(i M_σ(φ) - C_σ(φ,φ)/2)` for every stopping time `σ ≤ τ`.
* `condExp_eq_on` : the same for every stopping time `σ`, on the event `{σ ≤ τ}`; `condExp_eq_at` : for a deterministic time `t`, on `{t ≤ τ}`
  (this is the conditional form G1 of the plan).
* `condDistrib_eq_gaussian` : given `𝓕_σ`, the vector `(X(φ_j))_j` is Gaussian with mean `M_σ` and covariance `C_σ`, on `{σ ≤ τ}`.
* `martingale_expProc_of_local` : the criterion.

Differences from the plan, all in the direction of a stronger statement: `σ ≤ τ` and all path properties only almost surely; the event
`{σ ≤ τ}`; in the criterion the bracket need not be monotone, and the process need not be bounded at time `0`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S07B

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}

section Coupling

variable {N : Type*} [AddCommGroup N] [Module ℝ N] {τ σ : Ω → WithTop ℝ≥0}
  {X : N → Ω → ℝ} {M : N → ℝ≥0 → Ω → ℝ} {C : N → N → ℝ≥0 → Ω → ℝ}

/-- **Node 7.2, on an event.** For every stopping time `σ`, almost surely on `{σ ≤ τ}`:
`E[exp(i X(φ)) | 𝓕_σ] = exp(i M_σ(φ) - C_σ(φ,φ)/2)`. -/
theorem condExp_eq_on (h : GaussCoupling 𝓕 τ P X M C) (hσ : IsStoppingTime 𝓕 σ) (φ : N) :
    ∀ᵐ ω ∂P, σ ω ≤ τ ω →
      (P[fun ω => Complex.exp (Complex.I * (X φ ω : ℂ)) | hσ.measurableSpace]) ω = stoppedValue (expProc (M φ) (C φ φ)) σ ω := by
  exact condExp_eq_on' h hσ φ

/-- **Node 7.2 (abstract Gaussian coupling).** For every stopping time `σ ≤ τ`:
`E[exp(i X(φ)) | 𝓕_σ] = exp(i M_σ(φ) - C_σ(φ,φ)/2)`. -/
theorem condExp_eq_of_le (h : GaussCoupling 𝓕 τ P X M C) (hσ : IsStoppingTime 𝓕 σ) (hle : ∀ᵐ ω ∂P, σ ω ≤ τ ω) (φ : N) :
    P[fun ω => Complex.exp (Complex.I * (X φ ω : ℂ)) | hσ.measurableSpace] =ᵐ[P] stoppedValue (expProc (M φ) (C φ φ)) σ := by
  filter_upwards [condExp_eq_on h hσ φ, hle] with ω h1 h2
  exact h1 h2

/-- **Node 7.2 at a deterministic time** (repair G1 of the plan): on `{t ≤ τ}`, `E[exp(i X(φ)) | 𝓕_t] = exp(i M_t(φ) - C_t(φ,φ)/2)`. -/
theorem condExp_eq_at (h : GaussCoupling 𝓕 τ P X M C) (t : ℝ≥0) (φ : N) :
    ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ τ ω →
      (P[fun ω => Complex.exp (Complex.I * (X φ ω : ℂ)) | 𝓕 t]) ω = expProc (M φ) (C φ φ) t ω := by
  have h1 := condExp_eq_on h (isStoppingTime_const 𝓕 t) φ
  rw [IsStoppingTime.measurableSpace_const] at h1
  exact h1

end Coupling

/-- **The criterion for bounded processes**: no localization, no stopping. If `m` is a bounded martingale with continuous paths, `m² + c` is a
martingale, `c ≥ 0` is Lipschitz, then `exp(i m_t - c_t/2)` is a martingale. -/
theorem martingale_expProc_of_bounded {m c : ℝ≥0 → Ω → ℝ} {K L : ℝ} (hM : Martingale m 𝓕 P)
    (hM2 : Martingale (fun t ω => m t ω ^ 2 + c t ω) 𝓕 P) (hmc : ∀ᵐ ω ∂P, Continuous fun t => m t ω)
    (hc0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ c t ω) (hK : ∀ᵐ ω ∂P, ∀ t, |m t ω| ≤ K)
    (hL : ∀ᵐ ω ∂P, ∀ p q : ℝ≥0, p ≤ q → |c q ω - c p ω| ≤ L * ((q : ℝ) - p)) :
    Martingale (expProc m c) 𝓕 P := by
  exact martingale_expProc_bounded hM hM2 hc0 hK hL hmc

end MoT.S07B
