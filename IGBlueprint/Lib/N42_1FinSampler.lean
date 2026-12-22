import IGBlueprint.Outward
import IGBlueprint.S02Field
import IGBlueprint.Lib.N37_3Stage

/-!
# Node 42.1: the stage sampler exists

One Borel map of the variance, the word and the field gives the stage of the IG I coupling for every
ready word (node 2.3 and the stage graph of node 37.3). So `sampleStage` is a sampler.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint

def idFrame : Frame := ⟨hWin, id, id, fun _ => 0⟩

theorem idFrame_valid : idFrame.valid := by
  refine ⟨?_, differentiableOn_id, fun z hz => hz, fun z hz => hz, ⟨fun z _ => rfl, fun z _ => rfl⟩,
    continuousOn_const, fun z _ => ?_⟩
  · exact N2_3.isRegion_H
  · have h : deriv idFrame.coord.1 z = 1 := deriv_id z
    rw [h]
    exact ⟨one_ne_zero, by simp [idFrame, cis]⟩

theorem exists_sampler : ∃ S, Sampler S := by
  obtain ⟨g, hg, h⟩ := n2_3.2.2.2.1
  refine ⟨fun x => g (⟨x.1, x.2.1, idFrame⟩, x.2.2), hg.comp ?_, fun k hk w hw => ?_⟩
  · refine Measurable.prodMk ?_ (measurable_snd.comp measurable_snd)
    exact measurable_comap_iff.2 (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk measurable_const))
  · exact h ⟨k, w, idFrame⟩ ⟨hk.1, hw.1, idFrame_valid⟩ (N37_3Stage.recovers_stage hk.1 hw.1)

theorem sampler : Sampler sampleStage := Classical.epsilon_spec exists_sampler


end IGBlueprint.Lib.N42_1Fin
