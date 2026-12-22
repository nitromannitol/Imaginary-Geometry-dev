import IGBlueprint.Lib.N27_1_PairGiven
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N25_1GermLimit
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_2CutCoupling
import IGBlueprint.Lib.GivenOutput

/-! 27.1: a measurable reading of the pair has a Given kernel. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_1

theorem ReadGiven {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → Z} {X : Ω → Y}
    {K : Kernel Z Y} [IsMarkovKernel K] (hk : Given P F X K) [Nonempty Y]
    {D : Type} [MeasurableSpace D] {f : Z × Y → D} (hf : Measurable f) :
    ∃ J : Kernel Z D, IsMarkovKernel J ∧
      Given P F (fun ω => f (F ω,X ω)) J ∧
      ∀ z, J z = (K z).map (fun y => f (z,y)) := by

  have h := N29_2.given_comp_output (PairGiven hk) hf
  refine ⟨(Kernel.id ×ₖ K).map f, Kernel.IsMarkovKernel.map _ hf, ?_, fun z => ?_⟩
  · have e : (fun z => ((Kernel.id ×ₖ K) z).map f) = fun z => (Kernel.id ×ₖ K).map f z :=
      funext fun z => (Kernel.map_apply _ hf z).symm
    rw [e] at h
    exact h
  · ext B hB
    rw [Kernel.map_apply _ hf, Measure.map_apply hf hB,
      Measure.map_apply (show Measurable (fun y => f (z, y)) from hf.comp measurable_prodMk_left) hB,
      Kernel.id_prod_apply' _ _ (hf hB)]
    rfl

end IGBlueprint.Lib.N27_1
