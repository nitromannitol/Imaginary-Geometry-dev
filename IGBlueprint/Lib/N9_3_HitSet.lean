import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N4_6RandomMap

/-! 9.3/27. Hitting a disc is a Borel event on curves. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem HitSet (x : ℂ) (v : ℝ) :
    MeasurableSet {c : Curve | (c.finiteTrace ∩ Metric.ball x v).Nonempty} := by
  have hF : IsClosed ((pt '' Metric.ball x v)ᶜ : Set Sph) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).isClosed_compl
  have e : {c : Curve | (c.finiteTrace ∩ Metric.ball x v).Nonempty}
      = {c : Curve | c.trace ⊆ (pt '' Metric.ball x v)ᶜ}ᶜ := by
    ext c
    simp only [mem_setOf_eq, mem_compl_iff, not_subset, not_not]
    constructor
    · rintro ⟨z, hz, hb⟩
      exact ⟨pt z, hz, mem_image_of_mem _ hb⟩
    · rintro ⟨_, hp, z, hz, rfl⟩
      exact ⟨z, hp, hz⟩
  rw [e]
  exact (N17_2Chart.isClosed_traceIn hF).measurableSet.compl

end IGBlueprint.Lib.N9_3
