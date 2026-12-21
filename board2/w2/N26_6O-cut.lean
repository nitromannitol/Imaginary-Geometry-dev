import IGBlueprint.Lib.N26_6
import IGBlueprint.Lib.N26_6OddBase

/-!
# Node 26.6, second part: the odd case

For a smooth odd test `ψ` in `B(0, r)` and `G = Δψ · oddExt f` (an even integrand):

* `∫ G = 2 ∫_{Im > 0} G` (`integral_even`).
* With `Θ_c(z) = θ(c Im z)` (the profile of `N26_6`), `∫ Θ_c G → ∫_{Im > 0} G` as `c → ∞`.
* `ψ Θ_c` is supported in the half disk, where `oddExt f = f` is harmonic, so Green's identity
  gives `∫ Θ_c G = -∫ R_c` with `R_c = F (ψ ΔΘ_c + 2 ∇ψ · ∇Θ_c)` (`harm_step`).
* By `2 θ' + t θ'' = β`, `R_c` is the dyadic transverse test of `ψ₁ = ∂_y ψ(·, 0)` (`bank_eq`)
  up to a remainder bounded by `|F| (|t² θ''(t)| + |t θ'(t)|)` at `t = c Im z` (`E_bound`),
  which tends to `0` by dominated convergence. The weak boundary condition kills the main term.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Laplacian
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N26_6

open IGBlueprint IGBlueprint.Lib.N26_2
open QuantumZipper.K3 (gradInner laplacian_eq_fderiv_fderiv contDiff_fderiv_apply_K3
  laplacian_eq_zero_of_notMem_tsupport)

theorem harm_step {r : ℝ} {f : ℂ → ℝ} (hf : Harmonic (halfDisk r) f) (hb : chartBound f r)
    {β : ℝ → ℝ} (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0)
    (hn : ∀ t, 0 ≤ β t) (hi : ∫ t, β t = 1) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Metric.ball (0 : ℂ) r) {c : ℝ}
    (hc0 : 0 < c) :
    Integrable (Rf β ψ (oddExt f) c) ∧
      ∫ z, Th β c z * (Δ ψ z * oddExt f z) = -∫ z, Rf β ψ (oddExt f) c z :=
  harm_step_of_locallyIntegrable hf (locallyIntegrableOn_oddExt hf hb) hc hs hn hi hψ hψc hψs hc0

theorem bank_eq {r ρ : ℝ} {f : ℂ → ℝ} (hf : Harmonic (halfDisk r) f) (hb : chartBound f r)
    {ψ₁ : ℝ → ℝ} (h1 : smoothReal ψ₁) (h1s : ∀ x, ρ ≤ |x| → ψ₁ x = 0) {n : ℕ}
    (hn : ρ + ((2 : ℝ) ^ n)⁻¹ < r) :
    Integrable (Mf bb ψ₁ (oddExt f) (2 ^ n)) ∧
      against f (bankTest (hCap r) ψ₁ n) = ∫ z, Mf bb ψ₁ (oddExt f) (2 ^ n) z :=
  bank_eq_of_locallyIntegrable (locallyIntegrableOn_oddExt hf hb) h1 h1s hn

theorem odd_case {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ} (hf : Harmonic (halfDisk r) f)
    (hb : chartBound f r)
    (hw : ∀ ψ : ℝ → ℝ, smoothReal ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo (-r) r →
      Tendsto (fun n => against f (bankTest (hCap r) ψ n)) atTop (𝓝 0)) :
    ∀ ψ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : ℂ) r → (∀ z, ψ (conj z) = -ψ z) →
      ∫ z, Δ ψ z * oddExt f z = 0 := by
  intro ψ hψ hψc hψs hodd
  exact odd_case_single_of_locallyIntegrable hr hf (locallyIntegrableOn_oddExt hf hb)
    hψ hψc hψs hodd (fun h1 h1c h1r => hw (dI ψ) h1 h1c h1r)

end IGBlueprint.Lib.N26_6
