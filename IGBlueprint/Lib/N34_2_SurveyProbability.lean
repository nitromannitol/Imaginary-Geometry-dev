import IGBlueprint.S34InwardData
import IGBlueprint.Lib.N21_2Unique

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- 34.2/05. -/
theorem SurveyProbability (hp : p.good) (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) :
    IsProbabilityMeasure P ∧ ∀ j, IsFiniteMeasure (d.law P j) := by
  obtain ⟨hae, hmap⟩ := hd.1
  have hw : IsWPField (wpField p.r) :=
    Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hp).exists
  have : IsProbabilityMeasure (wpField p.r) := hw.1
  have h1 : P univ = 1 := by
    have h := congrArg (fun μ => μ univ) hmap
    simpa [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ] using h
  have hP : IsProbabilityMeasure P := ⟨h1⟩
  exact ⟨hP, fun j => by unfold InwardSurvey.law; infer_instance⟩

end IGBlueprint.Lib.N34_2
