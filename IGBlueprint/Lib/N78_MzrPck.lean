import IGBlueprint.Lib.N78_MxwCod

/-!
# Node 78.1, `BackStep`: the choice of the set of records

`pick`: for a null measurable event `A` and a map `Y` there is a measurable set of values which holds almost every value of `A`, and almost every point with its value in it has a
companion in `A` with the same readings.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzr
open IGBlueprint IGBlueprint.Lib

variable {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P]

theorem pick {Y : Ω → X} (hY : AEMeasurable Y P) {φ : X → ℕ → Bool} (hφ : Measurable φ) {A : Set Ω} (hA : NullMeasurableSet A P) {N : Set Ω} (hN : ∀ᵐ ω ∂P, ω ∈ N) :
    ∃ R : Set X, MeasurableSet R ∧ ∀ᵐ ω ∂P, (ω ∈ A → Y ω ∈ R) ∧ (Y ω ∈ R → ∃ ω₁ ∈ A ∩ N, φ (Y ω₁) = φ (Y ω)) := by
  obtain ⟨Y', hY', he⟩ := hY
  obtain ⟨A', hsub, hA', hAe⟩ := hA.exists_measurable_subset_ae_eq
  set κ := condDistrib id Y' P with hκ
  set R : Set X := {c | κ c A' = 0}ᶜ with hR
  have hRm : MeasurableSet R := ((κ.measurable_coe hA') (measurableSet_singleton 0)).compl
  have h1 : P (Y' ⁻¹' Rᶜ ∩ A') = 0 := by
    have g := (N21_2.given_condDistrib (P := P) hY'.aemeasurable (aemeasurable_id (μ := P))).2.2.2.2 Rᶜ A' hRm.compl hA'
    have e : {ω | Y' ω ∈ Rᶜ ∧ id ω ∈ A'} = Y' ⁻¹' Rᶜ ∩ A' := rfl
    rw [e] at g
    rw [g]
    exact setLIntegral_eq_zero (hY' hRm.compl) fun ω hω => not_not.1 hω
  have h2 := N78_Mxw.fibre_eq (P := P) hY' hφ (hN.and he)
  refine ⟨R, hRm, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, h2, he, hAe] with ω a1 a2 a3 a4
  rw [a3]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    exact a1 ⟨hc, (Eq.mpr a4 h : ω ∈ A')⟩
  · by_contra hc
    refine h (measure_mono_null (fun ω₁ h₁ => ?_) (ae_iff.1 a2))
    intro b
    exact hc ⟨ω₁, ⟨hsub h₁, b.2.1⟩, by rw [b.2.2]; exact b.1⟩

end IGBlueprint.Lib.N78_Mzr
