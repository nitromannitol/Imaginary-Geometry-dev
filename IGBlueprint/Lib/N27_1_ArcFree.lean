import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N25_6ChartObstruction
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N27_1_ComponentAvoid

/-! Node 27.1, card 75: the artificial segment misses both ends. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem ArcFree {p q : ℂ} {d : ℝ} {K : Set ℂ} (hp : p ∈ K) (hn : q ≠ p)
    (ha : ∀ t ∈ Ioc (0 : ℝ) 1, seg q d t ∉ K) (hb : (seg q d 1).re ≠ 0)
    (hq : 0 < q.im) :
    p ∉ seg q d '' Icc 0 1 ∧ (0 : ℂ) ∉ seg q d '' Icc 0 1 := by
  constructor
  · rintro ⟨t, ht, he⟩
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, seg_zero] at he
      exact hn he
    · exact ha t ⟨h0, ht.2⟩ (he ▸ hp)
  · rintro ⟨t, _, he⟩
    have him := congrArg Complex.im he
    rw [seg_im, Complex.zero_im] at him
    have ht1 : t = 1 := by
      rcases mul_eq_zero.1 him with h | h
      · linarith
      · exact absurd h hq.ne'
    rw [ht1] at he
    exact hb (by rw [he, Complex.zero_re])

end IGBlueprint.Lib.N27_1
