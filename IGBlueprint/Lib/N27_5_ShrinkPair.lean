import IGBlueprint.CommonGate
import IGBlueprint.Lib.N27_5_EnlargeRead

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem shrink_pair {k s t : ℝ} {a b : Passage} {U V : Window}
    {h : Fld U} {T : GatePair → Set HField} {g : GatePair} {H' : HField} {C : GateChart}
    (hv : V ≤ U) (hg : g.valid k) (ht : H' ∈ T g) (hc : C.good V)
    (he : coordField C.cap C.map C.arg (chi k) h = restrictField C.cap H')
    (ha : ∃ u, C.carries k a s (g.first k H') u)
    (hb : ∃ v, C.carries k b t (g.second k H') v) :
    RealizedPair k T (restrictField V h) a b s t := by
  obtain ⟨_, h2⟩ := enlarge_read hv hc k h
  exact ⟨g, H', C, hg, ht, hc, h2.trans he, ha, hb⟩
