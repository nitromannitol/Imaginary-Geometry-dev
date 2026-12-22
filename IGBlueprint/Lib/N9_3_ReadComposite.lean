import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N7_3OnePass

/-! 9.3/29. Borel reading of a composite chart. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem ReadComposite {X : Type} [MeasurableSpace X] {f : X → SphereMap} (hm : Measurable f) :
    ∃ G : X × SphereMap → SphereMap, Measurable G ∧
    ∀ t, ContinuousOn (f t) (closure half) → ∀ g : SphereMap,
      MapsTo g (closure half) (closure half) → EqOn (G (t,g)) (f t ∘ g) (closure half) := by
  obtain ⟨T, hT, hTe⟩ := N7_3OnePass.exists_chart_code
  refine ⟨fun p z => N42_1ChartRead.eval (T (f p.1)) (p.2 z), ?_, fun t ht g hg z hz => ?_⟩
  · refine measurable_pi_iff.2 fun z => N42_1ChartRead.measurable_eval.comp
      ((hT.comp (hm.comp measurable_fst)).prodMk ((measurable_pi_apply z).comp measurable_snd))
  · show N42_1ChartRead.eval (T (f t)) (g z) = f t (g z)
    unfold N42_1ChartRead.eval
    rw [dif_pos (hg hz)]
    exact hTe (f t) ht _

end IGBlueprint.Lib.N9_3
