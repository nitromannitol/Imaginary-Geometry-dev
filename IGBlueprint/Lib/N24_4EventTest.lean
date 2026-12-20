import IGBlueprint.Lib.N24_4ExtendTests
import IGBlueprint.Lib.N24_4
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Indicator tests recover event mixing and distinguish all bounded
observables in their sigma field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N24_4

variable {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsFiniteMeasure P] {T : Ω → Ω} {A B : Set Ω}

def eventTests (m : MeasurableSpace Ω) : Set (Ω → ℂ) :=
  {f | ∃ A, MeasurableSet[m] A ∧ f = A.indicator (fun _ => (1 : ℂ))}

theorem indicator_integral (P : Measure Ω) (T : Ω → Ω) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hT : Measurable T) (f g : Ω → ℂ) (n : ℕ) :
    (∫ x, A.indicator f x * B.indicator g (T^[n] x) ∂P) =
      ∫ x in A ∩ T^[n] ⁻¹' B, f x * g (T^[n] x) ∂P := by
  rw [← integral_indicator (hA.inter ((hT.iterate n) hB))]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  by_cases ha : x ∈ A <;> by_cases hb : T^[n] x ∈ B <;> simp [ha,hb,indicator]

theorem event_factors_iff (hT : Measurable T) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    factors P T (A.indicator (fun _ => (1 : ℂ))) (B.indicator (fun _ => (1 : ℂ))) ↔
      Tendsto (corr P T A B) atTop (𝓝 (P.real A * P.real B)) := by
  simp only [factors,indicator_integral P T hA hB hT,one_mul,integral_indicator hA,
    integral_indicator hB,setIntegral_const,Complex.real_smul,mul_one,← Complex.ofReal_mul]
  constructor
  · intro h
    simpa only [Function.comp_def,Complex.ofReal_re] using! (Complex.continuous_re.tendsto _).comp h
  · intro h
    exact (Complex.continuous_ofReal.tendsto _).comp h

theorem separates_events (hm : m ≤ mΩ) {f : Ω → ℂ} (hf : Measurable[m] f)
    (hb : ∀ᵐ x ∂P, ‖f x‖ ≤ 1) : separates P (eventTests m) f := by
  intro w hw ht
  have hzero : (fun _ : Ω => (0 : ℂ)) =ᵐ[P] P[w | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hw (fun _ _ _ => integrable_zero _ _ _)
      ?_ stronglyMeasurable_const.aestronglyMeasurable
    intro A hA _
    have h := ht _ ⟨A,hA,rfl⟩
    simp only [← indicator_mul_left,one_mul,integral_indicator (hm _ hA)] at h
    rw [integral_zero,h]
  have hi := hw.bdd_mul (hf.mono hm le_rfl).aestronglyMeasurable hb
  have he := condExp_bilin_of_stronglyMeasurable_left (.mul ℝ ℂ) hf.stronglyMeasurable hi hw
  rw [← integral_condExp hm]
  refine (integral_congr_ae he).trans ?_
  simp only [ContinuousLinearMap.mul_apply']
  rw [show (0 : ℂ) = ∫ _ : Ω, (0 : ℂ) ∂P by simp]
  apply integral_congr_ae
  filter_upwards [hzero] with x hx
  simp [← hx]

end IGBlueprint.Lib.N24_4
