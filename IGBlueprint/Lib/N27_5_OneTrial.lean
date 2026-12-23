import IGBlueprint.CommonGate

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem one_trial {k s t : ℝ} {a b : Passage} {e : Side} {d : ℝ}
    (hr : a.rule b k s t) (hs : a.signed b k s t e d)
    (hz : ¬ a.matchedOut b k s t) :
    (a.crossesAt b s t e ∧ e.sign*d ∈ Ioo (-π*chi k) 0) ∨
    (0 < e.sign*d ∧ e.sign*d < 2*lam k - π*chi k ∧
      a.onSide b s t e ∧ a.noCommonNear b s t) := by
  obtain ⟨hI, _, hc, hz', hp⟩ := hr.2.1 e d hs
  rcases lt_trichotomy (e.sign * d) 0 with h | h | h
  · exact Or.inl ⟨hc.1 h, hI.1, h⟩
  · exact absurd (hz'.1 h) hz
  · exact Or.inr ⟨h, hI.2, (hp.1 h).1, (hp.1 h).2⟩
