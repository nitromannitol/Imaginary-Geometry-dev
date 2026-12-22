import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1_FirstClear
import IGBlueprint.Lib.N27_1_KeepFoot

/-! Node 27.1, card 226: the later tail misses the cut set of an earlier front. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open TipCut

theorem TailAvoid {a : PlaneRay} {s T : ℝ} {q : ℂ} {d : ℝ}
    (ht : clearTail a s T) (hn : ∀ t ∈ Icc s T, q ≠ above a t)
    (ha : ∀ u ∈ Ioc (0 : ℝ) 1, seg q d u ∉ frontAt a T) :
    ∀ t ∈ Ioc s T, above a t ∉ cutSet (frontAt a s) q d := by
  intro t htm h
  have htI : t ∈ Icc s T := ⟨htm.1.le, htm.2⟩
  have hct := ht t htI
  rcases h with ⟨w, hw, e⟩ | h
  · have e' : w = a.η t := add_right_cancel e
    rcases hw with hw | ⟨v, hv, hv'⟩
    · exact hct.1 (e'.symm.trans hw)
    · exact hct.2 v (lt_of_le_of_lt hv htm.1) (hv'.trans e')
  · obtain ⟨u, hu, e⟩ := h
    rcases hu.1.eq_or_lt with h0 | h0
    · subst h0
      have hq : seg q d 0 = q := by simp [seg]
      exact hn t htI (hq.symm.trans e)
    · refine ha u ⟨h0, hu.2⟩ ?_
      rw [e]
      exact ⟨a.η t, Or.inr ⟨t, htm.2, rfl⟩, rfl⟩

end IGBlueprint.Lib.N27_1
