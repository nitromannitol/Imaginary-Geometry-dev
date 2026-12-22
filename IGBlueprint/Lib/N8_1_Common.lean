import IGBlueprint.Lib.N8_1_Types

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

/-! The common part of two measures (8.1, card 02). -/

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint InteractingSLE IGBlueprint.Lib

/-- The maximal common sub-measure `μ ⊓ ν` of two finite measures `μ, ν` via `Measure.rnDeriv`. -/
def infMeasure {X : Type} [MeasurableSpace X] (μ ν : Measure X) : Measure X :=
  (μ + ν).withDensity fun x => min (μ.rnDeriv (μ + ν) x) (ν.rnDeriv (μ + ν) x)

theorem infMeasure_le_left {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : infMeasure μ ν ≤ μ := by
  have hac : μ ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  calc infMeasure μ ν
      ≤ (μ + ν).withDensity (μ.rnDeriv (μ + ν)) :=
        withDensity_mono (ae_of_all _ fun x => min_le_left _ _)
    _ = μ := Measure.withDensity_rnDeriv_eq μ (μ + ν) hac

theorem infMeasure_le_right {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : infMeasure μ ν ≤ ν := by
  have hac : ν ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  calc infMeasure μ ν
      ≤ (μ + ν).withDensity (ν.rnDeriv (μ + ν)) :=
        withDensity_mono (ae_of_all _ fun x => min_le_right _ _)
    _ = ν := Measure.withDensity_rnDeriv_eq ν (μ + ν) hac

/-- Defect bound: `(μ univ).toReal - (infMeasure μ ν univ).toReal ≤ tv μ ν`. -/
theorem sub_infMeasure_univ_le_tv {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ univ).toReal - (infMeasure μ ν univ).toReal ≤ tv μ ν := by
  set σ := μ + ν
  set f := μ.rnDeriv σ
  set g := ν.rnDeriv σ
  have hf_m : Measurable f := Measure.measurable_rnDeriv μ σ
  have hg_m : Measurable g := Measure.measurable_rnDeriv ν σ
  have hμ_eq : σ.withDensity f = μ := Measure.withDensity_rnDeriv_eq μ σ (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have hν_eq : σ.withDensity g = ν := Measure.withDensity_rnDeriv_eq ν σ (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  set A : Set X := {x | g x ≤ f x}
  have hA : MeasurableSet A := measurableSet_le hg_m hf_m
  have hμA : μ A = ∫⁻ x in A, f x ∂σ := by rw [← hμ_eq, withDensity_apply _ hA]
  have hνA : ν A = ∫⁻ x in A, g x ∂σ := by rw [← hν_eq, withDensity_apply _ hA]
  have hinf_split : infMeasure μ ν univ = ∫⁻ x in A, g x ∂σ + ∫⁻ x in Aᶜ, f x ∂σ := by
    unfold infMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← lintegral_add_compl (fun x => min (f x) (g x)) hA]
    congr 1
    · refine setLIntegral_congr_fun hA (fun x hx => min_eq_right hx)
    · refine setLIntegral_congr_fun hA.compl (fun x hx => min_eq_left (le_of_not_ge hx))
  have hμ_split : μ univ = ∫⁻ x in A, f x ∂σ + ∫⁻ x in Aᶜ, f x ∂σ := by
    rw [← hμ_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_add_compl f hA]
  have hfin1 : ∫⁻ x in A, f x ∂σ ≠ ⊤ := by rw [← hμA]; exact measure_ne_top μ A
  have hfin2 : ∫⁻ x in A, g x ∂σ ≠ ⊤ := by rw [← hνA]; exact measure_ne_top ν A
  have hfin3 : ∫⁻ x in Aᶜ, f x ∂σ ≠ ⊤ := by
    have : ∫⁻ x in Aᶜ, f x ∂σ = μ Aᶜ := by rw [← hμ_eq, withDensity_apply _ hA.compl]
    rw [this]; exact measure_ne_top μ Aᶜ
  have hdiff : (μ univ).toReal - (infMeasure μ ν univ).toReal = (μ A).toReal - (ν A).toReal := by
    rw [hμ_split, hinf_split, hμA, hνA, ENNReal.toReal_add hfin1 hfin3, ENNReal.toReal_add hfin2 hfin3]
    ring
  rw [hdiff]
  exact (le_abs_self _).trans (N25_2.le_tv hA)

/-- Restriction monotonicity of `tv`: `tv (μ.restrict S) (ν.restrict S) ≤ tv μ ν`. -/
theorem tv_restrict_le {X : Type} [MeasurableSpace X] {μ ν : Measure X} {S : Set X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hS : MeasurableSet S) : tv (μ.restrict S) (ν.restrict S) ≤ tv μ ν := by
  unfold tv
  refine csSup_le ⟨0, ⟨∅, MeasurableSet.empty, by simp⟩⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  exact N25_2.le_tv (hA.inter hS)

end IGBlueprint.Lib.N8_1StageAlign
