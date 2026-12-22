import IGBlueprint.S06
import IGBlueprint.Lib.N15_7MissInterval
import IGBlueprint.Lib.N15_7OverOne
import IGBlueprint.Lib.N15_7Chamber
import IGBlueprint.Lib.N15_7FreeArc

/-!
# Node 15.7 (board draft, exclusive secondary): complete assembly of `IGBlueprint.n15_7`

Combines `N15_7OverOne` (`ae_overOne_snd`, `ae_visit_lt_adj`, `ae_visit_gt_adj`),
`N15_7MissInterval` (`positive_miss_Icc_right_adj`, strict via C2's published
`N6_4.chordal_map_ac` — zero open `n6_4` dependency!), `N15_7Chamber`
(`arc_preimage_Icc`, `freeArc_of_avoid_arc`), and `N15_7FreeArc` (`positive_overOne_freeArc_of`)
to prove the exact statement of `IGBlueprint.n15_7` strictly from the single explicit reversal
hypothesis `hrev : (adjLaw (dual K) (dual K - 4) (-dual K / 2)).map Curve.rev =
inChart exchange (adjLaw (dual K) (-dual K / 2) (dual K - 4))` (supplied at root by `IGBlueprint.n3_2`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_7

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_5 IGBlueprint.Lib.N3_2

/-- Complete standard-only reduction of `IGBlueprint.n15_7` to adjacent-weight reversal `hrev`
(zero open `n6_4` dependency, zero `AdjPairRect` dependency!). -/
theorem n15_7_of_rev (K : ℝ) (hK : narrow K) (μ : Measure Arms)
    (h : PlaneArms (dual K) (-dual K / 2) μ)
    (hrev : (adjLaw (dual K) (dual K - 4) (-dual K / 2)).map Curve.rev =
      inChart exchange (adjLaw (dual K) (-dual K / 2) (dual K - 4))) :
    (∀ᵐ z ∂μ, overOne z.2) ∧ Positive μ {z | overOne z.2 ∧ freeArc z} := by
  set k := dual K
  have hk := flowing_dual hK
  have hko := ordinary_dual hK
  have hm1 : -2 < k - 4 := neg_two_lt_m hK
  have hr1 : -2 < -k / 2 := by linarith [dual_lt_four hK]
  have hm_av : k - 4 < avoid k := by unfold avoid; linarith [dual_lt_four hK]
  have hover_mu : ∀ᵐ z ∂μ, overOne z.2 := ae_overOne_snd hK h
  have hover_snd : ∀ᵐ R ∂adjLaw k (-2 - (-k / 2)) (-k / 2), overOne R := ae_overOne_adj hK
  refine ⟨hover_mu, positive_overOne_freeArc_of hK hrev h hover_snd
    (fun hx₁ hx₁₂ => positive_miss_Icc_right_adj hk hr1 hm1 hx₁ hx₁₂) ?_⟩
  intro R hRfl hRov
  obtain ⟨x₁, x₂, hx₁, hx₁₂, _, _, harc⟩ := arc_preimage_Icc hRfl hRov
  refine ⟨x₁, x₂, hx₁, hx₁₂, ?_⟩
  filter_upwards [good_adjacent hko hr1 hm1,
    ae_visit_lt_adj hk hr1 hm1 hm_av hx₁,
    ae_visit_gt_adj hk hr1 hm1 hm_av (hx₁.trans hx₁₂)] with
    L₀ ⟨hLs, hLh⟩ ⟨u₀, hu₀, huL⟩ ⟨v₀, hv₀, hvL⟩ hmiss
  exact freeArc_of_avoid_arc hRfl hRov hx₁ hx₁₂ harc hLs hLh hmiss hu₀.1 hu₀.2 hv₀ huL hvL

end IGBlueprint.Lib.N15_7
