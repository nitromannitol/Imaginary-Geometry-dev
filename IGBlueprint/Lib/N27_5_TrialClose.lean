import IGBlueprint.CommonGate
import IGBlueprint.Lib.N27_5_SecondPass

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem trial_close {O : Window} {h : Fld O} {k s t : ℝ} {a b : Passage}
    {T : GatePair → Set HField}
    (test : ∀ ε : ℝ, 0 < ε → RealizedPair k T h a b s t ∧
      (a.rule b k s t ∨
       ((∃ p ∈ a.crossPairs b, dist p (s,t) < ε) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ a.crossPairs b, δ ≤ dist p (s,t)))) :
    ∀ U : GatePair → Set HField, (∀ g, T g ⊆ U g) →
      RealizedPair k U h a b s t ∧ a.rule b k s t := by
  intro U hU
  obtain ⟨⟨g, H', C, hg, ht, hc, he, ha, hb⟩, hr⟩ := second_pass test
  exact ⟨⟨g, H', C, hg, hU g ht, hc, he, ha, hb⟩, hr⟩
