import IGBlueprint.Lib.N27_4Root
import IGBlueprint.Lib.N27_4_ReferenceSupply
import IGBlueprint.Lib.N27_4_CoverRoot
import IGBlueprint.Lib.N27_4_AngleClause
import IGBlueprint.Lib.N27_4_VTApply

/-! Gate order and coverage for a pair of gates (Node 27.4): the reference pair and the clear
readings are supplied, so the statement follows from the corridor witness. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem clear_supply {k : ℝ} {e : Side} {g : GatePair} (hk : flowing k) (hg : g.ordered k e) :
    ClearSupply k e g := by
  intro δ_col p Ψ t_L t_R E f₀ a₀ uL_of uR_of hc
  exact ⟨clearNull_of_inputs hk hg hc, clearValid_of_inputs hk hg hc, card_clearCover hk hg hc⟩

theorem n27_4_actual (k : ℝ) (e : Side) (g : GatePair) (hk : flowing k) (hg : g.ordered k e) :
    g.sideGraph k e ∧
    ∀ K : ℕ → Set ℂ, (∀ i, IsClosed (K i)) →
      ∀ᵐ h ∂g.steps.law, (g.first k h).gateOrder (g.second k h) k e (g.height k) K :=
  n27_4_of_supply k e g hk hg (reference_supply hk hg) (clear_supply hk hg)

end IGBlueprint.Lib.N27_4
