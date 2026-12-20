import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.Basic

/-! # Node 4.1, L3 (iii): a deterministic conditional character gives independence

IG.tex 1490-1492 ("every finite list is independent of the stopped segment and the cap
restriction"). Node 2.2's `ProjectionTest` gives, for a finite orthonormal list, the conditional
characteristic function of the coefficient vector `Y` given a σ-algebra `J` as a deterministic
function `φ`. Then `Y` is independent of `J` (`indep_of_condExp_char`). For `A ∈ J`, the measures
`(P|_A).map Y` and `P(A) • P.map Y` have the same characteristic function `t ↦ P(A) φ(t)`
(`setIntegral_char_eq`), so they are equal (`Measure.ext_of_charFun`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped RealInnerProductSpace

namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {J : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

theorem continuous_char (t : E) : Continuous fun x : E => cexp (((⟪x, t⟫ : ℝ) : ℂ) * I) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)

theorem norm_char (x t : E) : ‖cexp (((⟪x, t⟫ : ℝ) : ℂ) * I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem integrable_char {Y : Ω → E} (hY : Measurable Y) (t : E) :
    Integrable (fun ω => cexp (((⟪Y ω, t⟫ : ℝ) : ℂ) * I)) P := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun ω => (norm_char _ _).le)
  exact ((continuous_char t).measurable.comp hY).aestronglyMeasurable

/-- The character integrated over an event of `J`. -/
theorem setIntegral_char_eq (hJ : J ≤ m0) {Y : Ω → E}
    (hY : Measurable Y) {φ : E → ℂ}
    (hc : ∀ t, P[fun ω => cexp (((⟪Y ω, t⟫ : ℝ) : ℂ) * I) | J] =ᵐ[P] fun _ => φ t)
    {A : Set Ω} (hA : MeasurableSet[J] A) (t : E) :
    ∫ ω in A, cexp (((⟪Y ω, t⟫ : ℝ) : ℂ) * I) ∂P = (P.real A : ℂ) * φ t := by
  rw [← setIntegral_condExp hJ (integrable_char (P := P) hY t) hA,
    setIntegral_congr_ae (hJ A hA) ((hc t).mono fun ω hω _ => hω), setIntegral_const,
    Complex.real_smul]

/-- **A deterministic conditional characteristic function gives independence.** -/
theorem indep_of_condExp_char (hJ : J ≤ m0) {Y : Ω → E}
    (hY : Measurable Y) {φ : E → ℂ}
    (hc : ∀ t, P[fun ω => cexp (((⟪Y ω, t⟫ : ℝ) : ℂ) * I) | J] =ᵐ[P] fun _ => φ t) :
    Indep (MeasurableSpace.comap Y inferInstance) J P := by
  rw [Indep_iff]
  rintro _ A ⟨B, hB, rfl⟩ hA
  -- the two measures on `E`
  set μA : Measure E := (P.restrict A).map Y with hμA
  set ν : Measure E := P A • P.map Y with hν
  have hAm : MeasurableSet A := hJ A hA
  have hcA : ∀ t, charFun μA t = (P.real A : ℂ) * φ t := by
    intro t
    rw [charFun_apply, hμA, integral_map hY.aemeasurable
      ((continuous_char t).measurable.aestronglyMeasurable)]
    exact setIntegral_char_eq hJ hY hc hA t
  have hcU : ∀ t, charFun (P.map Y) t = φ t := by
    intro t
    rw [charFun_apply, integral_map hY.aemeasurable
      ((continuous_char t).measurable.aestronglyMeasurable)]
    have h := setIntegral_char_eq hJ hY hc MeasurableSet.univ t
    rw [Measure.restrict_univ] at h
    rw [h, probReal_univ, Complex.ofReal_one, one_mul]
  have hcν : ∀ t, charFun ν t = (P.real A : ℂ) * φ t := by
    intro t
    rw [charFun_apply, hν, integral_smul_measure, ← charFun_apply, hcU, Complex.real_smul,
      measureReal_def]
  have heq : μA = ν := by
    have : IsFiniteMeasure μA := by rw [hμA]; infer_instance
    have : IsFiniteMeasure ν := ⟨by
      rw [hν, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
    exact Measure.ext_of_charFun (funext fun t => by rw [hcA, hcν])
  have h1 := congrArg (fun μ : Measure E => μ B) heq
  simp only [hμA, hν, Measure.map_apply hY hB, Measure.restrict_apply (hY hB),
    Measure.smul_apply, smul_eq_mul] at h1
  rw [h1, mul_comm]

end IGBlueprint.Lib.N4_1
