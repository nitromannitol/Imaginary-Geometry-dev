import IGBlueprint.Lib.N42_1FinGauss
import IGBlueprint.Lib.N25_2Pin
import InteractingSLE.GFF.LocalSets.IndepCharFun
import InteractingSLE.Spec.Sec7.Prop74BMain

/-!
# Node 42.1: a real variable independent of a field

`indep_of_char`: a real variable `N` whose characters factor against the characters of the tests of a
field `Y` is independent of `Y`, and `cis (t N)` has a constant conditional expectation given `Y`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5L InteractingSLE InteractingSLE.LocalSets

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]

theorem indep_of_char {N : Ω → ℝ} {Y : Ω → HField} (hN : Measurable N) (hY : Measurable Y)
    (h : ∀ (s : ℝ) (ψ : HTest), ∫ ω, cis (s * N ω) * cis (Y ω ψ) ∂κ =
      (∫ ω, cis (s * N ω) ∂κ) * ∫ ω, cis (Y ω ψ) ∂κ) :
    Indep (MeasurableSpace.comap N inferInstance) (MeasurableSpace.comap Y inferInstance) κ := by
  set X : Ω → HField := fun ω => shift 0 (N ω) with hX
  have hXa : ∀ ω (φ : HTest), X ω φ = N ω * mass φ := fun ω φ => by
    rw [hX]
    simp only [N25_2Pin.shift_apply]
    exact zero_add _
  have hXm : Measurable X := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    simp_rw [hXa]
    exact hN.mul_const _
  have h1 := indep_comap_sup_of_setIntegral_exp (𝓜 := ⊥) hXm hY bot_le (P := κ) fun Φ Ψ m hm => by
    have e1 : ∀ ω, Complex.exp (Complex.I * (X ω Φ : ℂ)) = cis (mass Φ * N ω) := fun ω => by
      rw [← cis_eq, hXa, mul_comm]
    simp_rw [e1, ← cis_eq]
    rcases MeasurableSpace.measurableSet_bot_iff.1 hm with rfl | rfl
    · simp
    · simpa using h (mass Φ) Ψ
  rw [sup_bot_eq] at h1
  obtain ⟨φ, hφ⟩ := Sec7.Prop74B.exists_testOn_integral_ne_zero
  have hφ' : mass φ ≠ 0 := hφ
  refine indep_of_indep_of_le_left h1 ?_
  have h2 : N = (fun T : HField => T φ / mass φ) ∘ X := funext fun ω => by
    simp only [Function.comp_apply]
    rw [hXa, mul_div_cancel_right₀ _ hφ']
  rw [h2, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (((LQGMetric.measurable_distOn_apply φ).div_const _).comap_le)

theorem condExp_cis_const {N : Ω → ℝ} {Y : Ω → HField} (hN : Measurable N) (hY : Measurable Y)
    (h : ∀ (s : ℝ) (ψ : HTest), ∫ ω, cis (s * N ω) * cis (Y ω ψ) ∂κ =
      (∫ ω, cis (s * N ω) ∂κ) * ∫ ω, cis (Y ω ψ) ∂κ) :
    κ[fun ω => cis (N ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[κ]
      (fun _ => ∫ ω, cis (N ω) ∂κ) ∧
    (Integrable N κ → κ[N | MeasurableSpace.comap Y inferInstance] =ᵐ[κ] fun _ => ∫ ω, N ω ∂κ) := by
  have h1 := indep_of_char hN hY h
  constructor
  · exact condExp_indep_eq hN.comap_le hY.comap_le
      ((measurable_cis.comp (comap_measurable N)).stronglyMeasurable) h1
  · exact fun _ => condExp_indep_eq hN.comap_le hY.comap_le (comap_measurable N).stronglyMeasurable h1

end IGBlueprint.Lib.N42_1Fin
