import IGBlueprint.Lib.CondKernelAe

/-!
# `HarmonicPart` of 79.1: the conditional law given a sigma field which reads a random variable

When the events of `F` are in `m` up to null sets, almost every conditional law given `m` sits on one value of `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace IGBlueprint.Lib.N79_1CmnHar

variable {Ω S : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] [MeasurableSpace S] [MeasurableSpace.CountablySeparated S]

/-- **The conditional laws are carried by one value.** -/
theorem kernel_const (hm : m ≤ mΩ) {F : Ω → S}
    (h : ∀ B : Set S, MeasurableSet B → ∃ E, MeasurableSet[m] E ∧ E =ᵐ[P] F ⁻¹' B) :
    ∀ᵐ ω ∂P, ∀ᵐ ω' ∂condExpKernel P m ω, F ω' = F ω := by
  obtain ⟨e, he, hinj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated S
  have hB : ∀ n, MeasurableSet {s | e s n = true} := fun n =>
    ((measurable_pi_apply n).comp he) (MeasurableSet.singleton true)
  choose E hE eE using fun n => h _ (hB n)
  have h1 : ∀ n, ∀ᵐ ω ∂P, ∀ᵐ ω' ∂condExpKernel P m ω, ω' ∈ E n ↔ ω ∈ E n := fun n => by
    have a := condExpKernel_ae_eq_condExp hm (μ := P) (hm _ (hE n))
    have b : P[(E n).indicator (fun _ => (1 : ℝ)) | m] = (E n).indicator fun _ => (1 : ℝ) :=
      condExp_of_stronglyMeasurable hm (stronglyMeasurable_const.indicator (hE n))
        ((integrable_const _).indicator (hm _ (hE n)))
    filter_upwards [a] with ω hω
    rw [b] at hω
    by_cases hmem : ω ∈ E n
    · rw [indicator_of_mem hmem] at hω
      have h2 : ∀ᵐ ω' ∂condExpKernel P m ω, ω' ∈ E n := by
        rw [ae_iff_prob_eq_one (hm _ (hE n)).mem]
        rw [Measure.real, ENNReal.toReal_eq_one_iff] at hω
        exact hω
      exact h2.mono fun ω' h' => iff_of_true h' hmem
    · rw [indicator_of_notMem hmem] at hω
      have h2 : ∀ᵐ ω' ∂condExpKernel P m ω, ω' ∉ E n := by
        rw [← measure_eq_zero_iff_ae_notMem]
        exact (measureReal_eq_zero_iff).1 hω
      exact h2.mono fun ω' h' => iff_of_false h' hmem
  have h3 : ∀ᵐ ω ∂P, ∀ n, ω ∈ E n ↔ e (F ω) n = true := ae_all_iff.2 fun n => (eE n).mem_iff
  filter_upwards [ae_all_iff.2 h1, h3, CondKernelAe.ae_ae_condExpKernel (m := m) h3] with ω a b c
  filter_upwards [ae_all_iff.2 a, c] with ω' a' c'
  refine hinj (funext fun n => ?_)
  exact Bool.eq_iff_iff.2 (((c' n).symm.trans (a' n)).trans (b n))

end IGBlueprint.Lib.N79_1CmnHar
