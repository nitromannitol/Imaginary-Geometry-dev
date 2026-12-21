import IGBlueprint.Lib.N4_1Graph
import IGBlueprint.Lib.N4_1Gauss
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.ConditionalExpectation

/-! In a projection test the discarded coordinates are independent of
both the safe record and its avoidance marker. An independent extra
coordinate can then be removed from the deterministic record graph. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N42_1MarkedProjection

variable {Ω E R Y : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace R] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A characteristic-function equality on every observation event
identifies the independent law of the coordinate on that event. -/
theorem indep_of_character_integrals {A : Ω → E} {Z : Ω → Y} (hA : Measurable A) (hZ : Measurable Z)
    (h : ∀ B : Set Y, MeasurableSet B → ∀ t : E,
      ∫ ω in Z ⁻¹' B, cexp (((⟪A ω,t⟫ : ℝ) : ℂ)*I) ∂P =
        ∫ _ω in Z ⁻¹' B, charFun (P.map A) t ∂P) : IndepFun Z A P := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun B C hB hC => ?_
  have he : (P.restrict (Z ⁻¹' B)).map A = P (Z ⁻¹' B) • P.map A := by
    haveI : IsFiniteMeasure (P (Z ⁻¹' B) • P.map A) := ⟨by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply,integral_map hA.aemeasurable (N4_1.continuous_char t).aestronglyMeasurable,
      charFun_apply,integral_smul_measure,← charFun_apply]
    simpa only [setIntegral_const,Complex.real_smul,measureReal_def] using h B hB t
  have hc := congrArg (fun μ : Measure E => μ C) he
  rwa [Measure.map_apply hA hC,Measure.restrict_apply (hA hC),inter_comm,
    Measure.smul_apply,smul_eq_mul,Measure.map_apply hA hC] at hc

/-- If the observation discloses the safe record on `S` and a function
of the retained coordinates on the complement, then the safe conditional
character and the unconditional retained-coordinate character imply
independence of the whole marked observation from the discarded coordinate. -/
theorem indep_marked_of_safe_character {A : Ω → E} {r : Ω → R} {Z : Ω → Y}
    (hA : Measurable A) (hr : Measurable r) {G : MeasurableSpace Ω}
    (hG : G ≤ mΩ) (hR : Measurable[G] r) (hZ : Measurable[G] Z)
    {S : Set Ω} (hS : MeasurableSet[G] S) {fallback : R → Y} (hf : Measurable fallback)
    (hfall : ∀ ω ∉ S, Z ω = fallback (r ω))
    (hχ : letI := mΩ; ∀ t : E, ∀ᵐ ω ∂P, ω ∈ S →
      P[fun ω' => cexp (((⟪A ω',t⟫ : ℝ) : ℂ)*I) | G] ω = charFun (P.map A) t)
    (hχR : letI := mΩ; ∀ t : E, P[fun ω => cexp (((⟪A ω,t⟫ : ℝ) : ℂ)*I) | MeasurableSpace.comap r inferInstance] =ᵐ[P]
      fun _ => charFun (P.map A) t) : letI := mΩ; IndepFun Z A P := by
  letI := mΩ
  refine indep_of_character_integrals hA (hZ.mono hG le_rfl) fun B hB t => ?_
  let χ : Ω → ℂ := fun ω => cexp (((⟪A ω,t⟫ : ℝ) : ℂ)*I)
  let c := charFun (P.map A) t
  have hint : Integrable χ P := N4_1.integrable_char hA t
  have hc : Integrable (fun _ : Ω => c) P := integrable_const _
  have hsafe (D : Set Ω) (hD : MeasurableSet[G] D) (hDS : D ⊆ S) :
      ∫ ω in D, χ ω ∂P = ∫ _ω in D, c ∂P := by
    rw [← setIntegral_condExp hG hint hD]
    refine setIntegral_congr_ae (hG _ hD) ?_
    filter_upwards [hχ t] with ω hω hDω
    exact hω (hDS hDω)
  let D := Z ⁻¹' B
  let C := (fallback ∘ r) ⁻¹' B
  have hD : MeasurableSet[G] D := hZ hB
  have hC : MeasurableSet[MeasurableSpace.comap r inferInstance] C := ⟨fallback ⁻¹' B,hf hB,rfl⟩
  have hCG : MeasurableSet[G] C := (hf.comp hR) hB
  have hCeq : ∫ ω in C, χ ω ∂P = ∫ _ω in C, c ∂P := by
    rw [← setIntegral_condExp hr.comap_le hint hC]
    exact setIntegral_congr_ae (hr.comap_le _ hC) ((hχR t).mono fun ω hω _ => hω)
  have hDS := hsafe (D ∩ S) (hD.inter hS) inter_subset_right
  have hCS := hsafe (C ∩ S) (hCG.inter hS) inter_subset_right
  have hdiff : D \ S = C \ S := by
    ext ω
    by_cases hω : ω ∈ S
    · simp [hω]
    · simp [D,C,hω,hfall ω hω]
  have hCs : ∫ ω in C \ S, χ ω ∂P = ∫ _ω in C \ S, c ∂P := by
    have h1 := integral_inter_add_sdiff (μ := P) (s := C) (f := χ) (hG _ hS) hint.integrableOn
    have h2 := integral_inter_add_sdiff (μ := P) (s := C) (f := fun _ => c) (hG _ hS) hc.integrableOn
    rw [hCS,hCeq,← h2] at h1
    exact add_left_cancel h1
  change ∫ ω in D, χ ω ∂P = ∫ _ω in D, c ∂P
  rw [← integral_inter_add_sdiff (μ := P) (s := D) (f := χ) (hG _ hS) hint.integrableOn,
    ← integral_inter_add_sdiff (μ := P) (s := D) (f := fun _ => c) (hG _ hS) hc.integrableOn,hDS,hdiff,hCs]

end IGBlueprint.Lib.N42_1MarkedProjection

#print axioms IGBlueprint.Lib.N42_1MarkedProjection.indep_of_character_integrals
#print axioms IGBlueprint.Lib.N42_1MarkedProjection.indep_marked_of_safe_character
