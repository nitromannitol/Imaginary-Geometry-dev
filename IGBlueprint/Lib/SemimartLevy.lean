import InteractingSLE.Spec.ZhanGT4.A1RefCDBrownian
import Mathlib.Probability.Distributions.Gaussian.Real

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.Semimart

/-! # Brownian motion from conditional characters

IG.tex 9180-9195: "Thus `exp(iξN_t + ξ²t/2)` is a martingale ... The conditional increments are
Brownian ... For real means use all frequencies." In integrated form: if for every frequency `ξ`,
every `s ≤ t` and every `A ∈ 𝓖_s`,
`∫_A exp(iξ(B_t − B_s)) dP = P(A) exp(−ξ²(t − s)/2)`,
then the law of `B_t − B_s` restricted to `A` is `P(A)` times the centered Gaussian of variance
`t − s` (`map_restrict_eq`, by uniqueness of characteristic functions of finite measures). Hence
the increments are Gaussian and independent of the past, and `B` is a filtered Brownian motion
(`isFilteredBrownianReal_of_char`, through Leo's `isFilteredBrownianReal_of_gaussian_increments`). -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem charFun_smul_measure (c : ℝ≥0∞) (μ : Measure ℝ) (ξ : ℝ) :
    charFun (c • μ) ξ = c.toReal * charFun μ ξ := by
  rw [charFun_apply_real, charFun_apply_real, integral_smul_measure, real_smul]

/-- The restricted law of an increment with Gaussian characters. -/
theorem map_restrict_eq {Δ : Ω → ℝ} (hΔ : Measurable Δ) {v : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet A)
    (h : ∀ ξ : ℝ, ∫ ω in A, cexp (ξ * Δ ω * I) ∂P = P.real A * cexp (-(v * ξ ^ 2 / 2))) :
    (P.restrict A).map Δ = P A • gaussianReal 0 v := by
  haveI : IsFiniteMeasure (P A • gaussianReal 0 v) := ⟨by
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact measure_lt_top P A⟩
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_smul_measure, charFun_gaussianReal, charFun_apply_real,
    integral_map hΔ.aemeasurable (by fun_prop), h ξ, measureReal_def]
  congr 1
  congr 1
  push_cast
  ring

/-- **Brownian motion from conditional characters.** -/
theorem isFilteredBrownianReal_of_char {𝓖 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (ha : Adapted 𝓖 B) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (hc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hchar : ∀ (ξ : ℝ) (s t : ℝ≥0), s ≤ t → ∀ A, MeasurableSet[𝓖 s] A →
      ∫ ω in A, cexp (ξ * (B t ω - B s ω) * I) ∂P =
        P.real A * cexp (-(((t : ℝ) - s) * ξ ^ 2 / 2))) :
    InteractingSLE.IsFilteredBrownianReal 𝓖 B P := by
  have hm : ∀ t, Measurable (B t) := fun t => (ha t).mono (𝓖.le t) le_rfl
  have hd : ∀ s t : ℝ≥0, Measurable fun ω => B t ω - B s ω := fun s t => (hm t).sub (hm s)
  have hres : ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[𝓖 s] A →
      (P.restrict A).map (fun ω => B t ω - B s ω) = P A • gaussianReal 0 (t - s) :=
    fun s t hst A hA => map_restrict_eq (hd s t) (𝓖.le s A hA) fun ξ => by
      have := hchar ξ s t hst A hA
      push_cast at this ⊢
      rw [this, NNReal.coe_sub hst]
      push_cast; ring_nf
  have hlaw : ∀ s t : ℝ≥0, s ≤ t →
      HasLaw (fun ω => B t ω - B s ω) (gaussianReal 0 (t - s)) P := fun s t hst => by
    refine ⟨(hd s t).aemeasurable, ?_⟩
    have := hres s t hst univ MeasurableSet.univ
    rwa [Measure.restrict_univ, measure_univ, one_smul] at this
  refine InteractingSLE.ZhanGT4.A1RefCD.isFilteredBrownianReal_of_gaussian_increments ha h0 hc
    hlaw fun s t hst => ?_
  rw [Indep_iff]
  intro S A hS hA
  obtain ⟨E, hE, rfl⟩ := hS
  have h1 := congrArg (fun μ : Measure ℝ => μ E) (hres s t hst A hA)
  simp only [Measure.map_apply (hd s t) hE, Measure.restrict_apply ((hd s t) hE),
    Measure.smul_apply, smul_eq_mul] at h1
  have h2 : P ((fun ω => B t ω - B s ω) ⁻¹' E) = gaussianReal 0 (t - s) E := by
    rw [← Measure.map_apply (hd s t) hE, (hlaw s t hst).map_eq]
  rw [h1, h2, mul_comm]

end IGBlueprint.Lib.Semimart
