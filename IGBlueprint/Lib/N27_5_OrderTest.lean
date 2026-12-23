import IGBlueprint.CommonGate
import IGBlueprint.S27Order

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem order_test {k : ℝ} (hk : flowing k) {T : GatePair → Set HField}
    (ht : Typical k T) :
    Typical k (fun g => {h | h ∈ T g ∧ ∀ e, g.ordered k e →
      (g.first k h).gateOrder (g.second k h) k e (g.height k) (fun _ => ∅)}) := by
  intro g hg
  have ho : ∀ e : Side, ∀ᵐ h ∂g.steps.law, g.ordered k e →
      (g.first k h).gateOrder (g.second k h) k e (g.height k) (fun _ => ∅) := by
    intro e
    by_cases h : g.ordered k e
    · exact ((n27_4 k e g hk h).2 (fun _ => ∅) fun _ => isClosed_empty).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [ht g hg, ho .left, ho .right] with h h1 h2 h3
  exact ⟨h1, fun e => by cases e <;> assumption⟩
