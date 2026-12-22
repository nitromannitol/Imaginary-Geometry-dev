import IGBlueprint.S03
import IGBlueprint.Lib.N15_7Assembly

/-!
# Node 15.7 (board draft, exclusive secondary): root application (`n15_7_root`)

Instantiates the standard-only theorem `N15_7.n15_7_of_rev` with declared ancestor `IGBlueprint.n3_2`.
Requires zero open `n6_4` dependency (interval avoidance is strictly proved via published
`N6_4.chordal_map_ac`), and zero `AdjPairRect` dependency — its only inherited carriers are the
two reviewed carriers of `IGBlueprint.n3_2` (`External.Yu.prop_2_1` and `External.Zhan.reversal_one_force`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_7

open IGBlueprint IGBlueprint.Lib.N15_5

theorem n15_7_root (K : ℝ) (hK : narrow K) (μ : Measure Arms)
    (h : PlaneArms (dual K) (-dual K / 2) μ) :
    (∀ᵐ z ∂μ, overOne z.2) ∧ Positive μ {z | overOne z.2 ∧ freeArc z} :=
  n15_7_of_rev K hK μ h
    ((n3_2 (dual K) (dual K - 4) (-dual K / 2)
      (flowing_dual hK) (neg_two_lt_m hK) (by linarith [dual_lt_four hK])).1)

end IGBlueprint.Lib.N15_7
