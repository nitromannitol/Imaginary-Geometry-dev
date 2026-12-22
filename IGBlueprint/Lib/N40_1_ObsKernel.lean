import IGBlueprint.Lib.N40_1_KeepRead
import IGBlueprint.Lib.N7_3Base

/-! The word law as a Markov kernel of the switch observation. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

theorem ObsKernel {k : ℝ} (hk : flowing k) :
    ∃ K : Kernel Obs40 HField, IsMarkovKernel K ∧
      ∀ r : Obs40, r.2.1.ordered → K r = r.2.1.field k := by
  let K : Kernel Obs40 HField := ⟨fun r => r.2.1.field k,
    (N7_3Base.measurable_word_field k hk.1).comp measurable_snd.fst⟩
  have hK : IsMarkovKernel K :=
    ⟨fun r => N7_3Base.isProbabilityMeasure_word_field hk.1 r.2.1⟩
  exact ⟨K,hK,fun r _ => rfl⟩

end IGBlueprint.Lib.N40_1
