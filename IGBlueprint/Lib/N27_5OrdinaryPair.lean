import IGBlueprint.Lib.N27_5NearSelection
import IGBlueprint.Lib.N27_5Merged
import IGBlueprint.Lib.N27_5ChartFacts
import IGBlueprint.Lib.N27_5_OrdinaryFromNear
import IGBlueprint.Lib.N27_3_OneWitness

/-! 27.5, ordinary pairs, from the four statements on the two rays of
27.3. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem ruleOfOne (k : ℝ) : RuleOfOne k :=
  fun _ _ _ _ _ _ ha ca hb cb h hd hn hz hp => N27_3.rule_of_one ha ca hb cb h hd hn hz hp

theorem ordinaryPair {k : ℝ} (hk : flowing k) {T : GatePair → Set HField}
    (ht : Typical k T) (hB : Banks k) (hs : ShortHelpers k) (hf : N27_3.First k)
    (hc : N27_3.ContinueAt k) (hjn : JointNear k)
    (hg : Typical k (fun g => {h | N27_3.BoundedGap k g h ∧ N27_3.Outcomes k g h})) :
    Ordinary k T :=
  ordinary_of_nearSelection hk hB hf hc hjn (ruleOfOne k) (chartFacts hk) (merged k) ht hg
    (nearSelection hk hB hs)

end IGBlueprint.Lib.N27_5
