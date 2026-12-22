import IGBlueprint.Lib.N27_3Defs
import IGBlueprint.Lib.N27_4_Actual

/-! Node 27.3: the three outcomes at an oriented gate contact. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint

variable {k : ℝ}

/-- Negative gap inside the bounded range: the oriented contact is a crossing and the only one. -/
theorem ae_cross_outcome (hk : flowing k) (g : GatePair) (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law, ∀ e T s t, Oriented k g h e T s t →
      e.sign * g.height k < 0 → lam k * (k / 2 - 2) < e.sign * g.height k →
      (g.first k h).crossesAt (g.second k h) s t e ∧
        ∀ p ∈ (g.first k h).gateContacts (g.second k h), p ≠ (s, t) →
          p ∉ (g.first k h).crossPairs (g.second k h) := by
  sorry

/-- Zero gap: the two lines agree after the oriented contact. -/
theorem ae_match_outcome (hk : flowing k) (g : GatePair) (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law, ∀ e T s t, Oriented k g h e T s t →
      e.sign * g.height k = 0 → (g.first k h).matchedOut (g.second k h) k s t := by
  sorry

theorem gates (hk : flowing k) (hb : Typical k (fun g => {h | BoundedGap k g h})) :
    Typical k (fun g => {h | BoundedGap k g h ∧ Outcomes k g h}) := by
  intro g hg
  have h4 : ∀ᵐ h ∂g.steps.law, ∀ e : Side, g.ordered k e →
      (g.first k h).gateOrder (g.second k h) k e (g.height k) (fun _ => ∅) := by
    have h1 : ∀ e : Side, ∀ᵐ h ∂g.steps.law, g.ordered k e →
        (g.first k h).gateOrder (g.second k h) k e (g.height k) (fun _ => ∅) := by
      intro e
      by_cases he : g.ordered k e
      · exact ((N27_4.n27_4_actual k e g hk he).2 (fun _ => ∅) (fun _ => isClosed_empty)).mono
          fun _ h _ => h
      · exact ae_of_all _ fun _ h => (he h).elim
    filter_upwards [h1 .left, h1 .right] with h hl hr e
    cases e
    exacts [hl, hr]
  filter_upwards [hb g hg, h4, ae_cross_outcome hk g hg, ae_match_outcome hk g hg]
    with h hbd ho hc hm
  refine ⟨hbd, fun e T s t hor => ⟨fun hD => ?_, fun hD => hm e T s t hor hD, fun hD => ?_⟩⟩
  · have hlam : 0 < lam k := by
      show 0 < Real.pi / Real.sqrt k
      exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
    have hlow := (hbd e T s t hor).1
    refine hc e T s t hor hD ?_
    have : k / 2 - 2 < e.sign * g.height k / lam k := by
      unfold crit at hlow
      linarith
    rw [lt_div_iff₀ hlam] at this
    linarith
  · exact ho e ⟨hg, hor.1, hD⟩

end IGBlueprint.Lib.N27_3
