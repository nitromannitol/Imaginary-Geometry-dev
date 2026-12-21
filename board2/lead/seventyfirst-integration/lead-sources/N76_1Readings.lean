import IGBlueprint.Lib.N76_1ReadingWeights
import IGBlueprint.Lib.N76_1VagueReader
import IGBlueprint.Lib.N76_1Reflection

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal
namespace IGBlueprint.Lib.N76_1Readings
open N76_1VagueReader N76_1VagueLocal N76_1Reflection

theorem measurable_areaLimit (U : Window) (γ : ℝ) : Measurable (areaLimit (U:=U) γ) := by
  exact measurable_measure_choice U.isOpen (m:=fun n h=>localArea γ h ((2:ℝ)^n)⁻¹)
    (fun n=>measurable_areaApprox U γ _) (fun f hf _ _ n=>measurable_areaIntegral U γ _ (by positivity) hf.measurable)

theorem measurable_lengthLimit (U : Window) (γ : ℝ) (I : Set ℝ) (hI : IsOpen I) : Measurable (lengthLimit (U:=U) γ I) := by
  exact measurable_measure_choice hI (m:=fun n h=>localLength γ I h ((2:ℝ)^n)⁻¹)
    (fun n=>measurable_lineApprox U γ _ I) (fun f hf _ _ n=>measurable_lineIntegral U γ _ I (by positivity) hf.measurable)

theorem measurable_stripLengthLimit (γ : ℝ) : Measurable (stripLengthLimit γ) := by
  refine measurable_measure_choice isOpen_univ (m:=fun n h=>stripLengthApprox γ h ((2:ℝ)^n)⁻¹) (fun n=>?_) (fun f hf _ _ n=>?_)
  · unfold stripLengthApprox
    split_ifs
    · exact measurable_stripApprox γ _
    · exact measurable_const
  · unfold stripLengthApprox
    split_ifs
    · exact measurable_stripIntegral γ _ (by positivity) hf.measurable
    · simp

/-- The entire exact measurable-reading clause of 76.1. -/
theorem quantumReadingsMeasurable (γ : ℝ) : QuantumReadingsMeasurable γ := by
  refine ⟨measurable_reflected_choice disk_conj,?_,measurable_stripShore,measurable_inwardTerm,
    measurable_inwardInner,measurable_inwardAverage,measurable_inwardConverges,measurable_stripLengthLimit γ⟩
  intro U
  exact ⟨measurable_circleTerm U,measurable_quantumCircle U,measurable_circleConverges U,
    measurable_areaLimit U γ,measurable_lengthLimit U γ⟩

end IGBlueprint.Lib.N76_1Readings

#print axioms IGBlueprint.Lib.N76_1Readings.quantumReadingsMeasurable
