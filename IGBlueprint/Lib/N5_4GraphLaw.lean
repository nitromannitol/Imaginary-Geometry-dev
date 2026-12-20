import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_5ZT

/-! The field graph and its chordal marginal follow from the early
stage determination and paired marginals. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace IGBlueprint.Lib.N5_4

theorem fieldGraph_graphPath {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    FieldGraph k w (graphPath k w) := Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk hw)

theorem hasLawOn_graphPath {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    HasLawOn (w.field k) (graphPath k w) (chordal k w) := by
  obtain ⟨hGm,hG⟩ := fieldGraph_graphPath hk hw
  refine ⟨hGm.aemeasurable,?_⟩
  rw [← N4_1.paired_snd' hk hw,Measure.map_map hGm measurable_snd,← N4_5ZT.paired_fst hk hw]
  exact Measure.map_congr hG

end IGBlueprint.Lib.N5_4
