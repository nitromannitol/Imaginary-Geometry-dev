import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N27_4_LabelMixture
import IGBlueprint.Lib.N27_4_RefCarrier
import IGBlueprint.Lib.N27_4_RefComparison
import IGBlueprint.Lib.N27_4_RefPositive
import IGBlueprint.Lib.N27_4_RefSupply

/-! The reference supply of a gate pair (Node 27.4, card 216). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

attribute [local instance] N7_1F.isProb_word

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem reference_supply {k : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e) : RefSupply k e g := by
  obtain ⟨z, hp⟩ := RefCut.choose_positive hk hg
  obtain ⟨r, L, R, G, hr, hc, hl⟩ := z.carrier hk hg
  exact z.mixture hk hg hc hr hp hl

end IGBlueprint.Lib.N27_4
