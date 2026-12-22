import IGBlueprint.Lib.N27_3_CrossData
import IGBlueprint.Lib.N27_3_StrictVisits
import IGBlueprint.Lib.N27_3_NoLaterSwitch
import IGBlueprint.Lib.N27_3_ChartSide

/-! The negative gap of node 27.3: an oriented contact of two lines is a single crossing. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

variable {k : ℝ}

theorem ae_cross_outcome (hk : flowing k) (g : GatePair) (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law, ∀ e T s t, Oriented k g h e T s t →
      e.sign * g.height k < 0 → lam k * (k / 2 - 2) < e.sign * g.height k →
      (g.first k h).crossesAt (g.second k h) s t e ∧
        ∀ p ∈ (g.first k h).gateContacts (g.second k h), p ≠ (s,t) →
          p ∉ (g.first k h).crossPairs (g.second k h) := by
  filter_upwards [crossData_ae hk g hg] with h hx e T s t ho hn hl
  have hd := hx e T s t ho hn hl
  obtain ⟨hp,F,hf,hi,_⟩ := ho.2.2.2.2
  exact ⟨⟨hp,F,hf,hi.2,strictVisits ho hd F hf (chartSide ho hd F hf)⟩,
    noLaterSwitch ho hd⟩

end IGBlueprint.Lib.N27_3
