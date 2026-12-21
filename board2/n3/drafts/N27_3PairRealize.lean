import IGBlueprint.Lib.N27_3CorridorChart

/-!
# Node 27.3 — Unified Ordered `GatePair` Rule Assembly (`N27_3PairRealize`)

Strict standard-only helper module (zero `sorry`s) combining `h27_4 : N27_4Hyp k`,
`rule_of_gateOrder`, and `ae_no_firstAt_of_large_gap` into the complete a.s. first-contact
rule for every ordered `GatePair` (`g.ordered k e`), ready for direct plug-in to
`N27_3PairRule.ae_firstAt_rule_of_countable_gateCharts` and
`N27_3CorridorChart.ae_corridor_pullback_of_ac`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- Monotonicity of `Passage.gateArc`: if `a.gateArc T` and `0 < s ≤ T`, then `a.gateArc s`. -/
theorem gateArc_of_le {a : Passage} {s T : ℝ} (hT : a.gateArc T) (hs0 : 0 < s) (hsT : s ≤ T) :
    a.gateArc s :=
  ⟨hs0, lt_of_le_of_lt hsT hT.2.1,
   hT.2.2.1.mono (Icc_subset_Icc_right hsT),
   hT.2.2.2.mono_left (Ioc_subset_Ioc_right hsT)⟩

/-- **Complete a.s. first-contact rule for any ordered `GatePair` (`g.ordered k e`)**:
Combines `h27_4 e g hg` (`0 < e.sign * g.height k < 2λ - πχ`, bounce regime) and
`ae_no_firstAt_of_large_gap` (`2λ - πχ ≤ e.sign * g.height k`, avoidance regime)
to conclude that under `g.steps.law`, a.s. every fresh first contact on the gate arcs
satisfies `(g.first k h).rule (g.second k h) k u₁ u₂`! -/
theorem ae_gatePair_ordered_firstAt_rule {k : ℝ} (hk : flowing k)
    (h27_4 : N27_4Hyp k) {e : Side} {g : GatePair} (hg : g.ordered k e) :
    ∀ᵐ h ∂g.steps.law, ∀ u₁ u₂,
      (g.first k h).gateArc u₁ → (g.second k h).gateArc u₂ →
      ((g.first k h).pos u₁ = (g.second k h).pos u₂) →
      (∃ u_T, (g.first k h).gateArc u_T ∧ (g.first k h).firstAt (g.second k h) u_T u₁ u₂) →
      (g.first k h).rule (g.second k h) k u₁ u₂ := by
  by_cases hlt : e.sign * g.height k < 2 * lam k - π * chi k
  · have hgo := (h27_4 e g hg).2 (fun _ => ∅) (fun _ => isClosed_empty)
    filter_upwards [hgo] with h hord u₁ u₂ hga₁ hga₂ hpos ⟨u_T, _, hfa⟩
    have hp : (u₁, u₂) ∈ (g.first k h).gateContacts (g.second k h) := ⟨hga₁, hga₂, hpos⟩
    obtain ⟨hon, hsig, hnc, _, _⟩ := hord (u₁, u₂) hp
    exact rule_of_gateOrder hk hfa ⟨hg.2.2, hlt⟩ hon hsig hnc
  · push_neg at hlt
    have hno := ae_no_firstAt_of_large_gap hk hg.1 hg.2.1 hlt
    filter_upwards [hno] with h havoid u₁ u₂ _ hga₂ _ ⟨u_T, hgaT, hfa⟩
    exact False.elim (havoid u_T u₁ u₂ hgaT hga₂ hfa)

/-- Variant matching the exact signature of `ae_firstAt_rule_of_countable_gateCharts`
when `u_T` is restricted to `gateArc u_T` (e.g., via `u_T = min T ...` inside `gateArc`). -/
theorem ae_gatePair_ordered_rule_of_firstAt {k : ℝ} (hk : flowing k)
    (h27_4 : N27_4Hyp k) {e : Side} {g : GatePair} (hg : g.ordered k e) :
    ∀ᵐ h ∂g.steps.law, ∀ T u₁ u₂,
      (g.first k h).gateArc T → (g.second k h).gateArc u₂ →
      (g.first k h).firstAt (g.second k h) T u₁ u₂ →
      (g.first k h).rule (g.second k h) k u₁ u₂ := by
  filter_upwards [ae_gatePair_ordered_firstAt_rule hk h27_4 hg] with h hrule T u₁ u₂ hgaT hga₂ hfa
  have hu₁_pos : 0 < u₁ := hfa.2.2.1.2.1.1.1
  have hga₁ : (g.first k h).gateArc u₁ := gateArc_of_le hgaT hu₁_pos hfa.2.1.le
  exact hrule u₁ u₂ hga₁ hga₂ hfa.2.2.2.2.1 ⟨T, hgaT, hfa⟩

/-- **Later-contact positive `GatePair` rule at ALL `gateContacts` (no `firstAt` required!)**:
For any ordered `GatePair` (`g.ordered k e`) with `e.sign * g.height k < 2 * lam k - π * chi k`,
under `g.steps.law`, a.s. EVERY contact `p ∈ (g.first k h).gateContacts (g.second k h)`
(including later contacts with infinitely many accumulating earlier horizontal contacts)
satisfies `(g.first k h).rule (g.second k h) k p.1 p.2`! -/
theorem ae_gatePair_positive_gateContacts_rule {k : ℝ} (hk : flowing k)
    (h27_4 : N27_4Hyp k) {e : Side} {g : GatePair} (hg : g.ordered k e)
    (hlt : e.sign * g.height k < 2 * lam k - π * chi k) :
    ∀ᵐ h ∂g.steps.law, ∀ p ∈ (g.first k h).gateContacts (g.second k h),
      (g.first k h).rule (g.second k h) k p.1 p.2 := by
  have hgo := (h27_4 e g hg).2 (fun _ => ∅) (fun _ => isClosed_empty)
  filter_upwards [hgo] with h hord p hp
  obtain ⟨hon, hsig, hnc, _, _⟩ := hord p hp
  exact rule_of_positive_gateOrder_at_pairedAt hk ⟨hg.2.2, hlt⟩ hon hsig hnc

end IGBlueprint.Lib.N27_3
