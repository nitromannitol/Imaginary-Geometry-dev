import IGBlueprint.CommonGate

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem second_pass {O : Window} {h : Fld O} {k s t : ℝ} {a b : Passage}
    {T : GatePair → Set HField}
    (test : ∀ ε : ℝ, 0 < ε → RealizedPair k T h a b s t ∧
      (a.rule b k s t ∨
       ((∃ p ∈ a.crossPairs b, dist p (s,t) < ε) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ a.crossPairs b, δ ≤ dist p (s,t)))) :
    RealizedPair k T h a b s t ∧ a.rule b k s t := by
  obtain ⟨hR, h1⟩ := test 1 one_pos
  refine ⟨hR, ?_⟩
  rcases h1 with h1 | ⟨_, δ, hδ, hb⟩
  · exact h1
  obtain ⟨_, h2⟩ := test δ hδ
  rcases h2 with h2 | ⟨⟨p, hp, hd⟩, _⟩
  · exact h2
  exact absurd hd (not_lt.2 (hb p hp))
