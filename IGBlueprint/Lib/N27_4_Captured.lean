import IGBlueprint.Lib.N27_4_NestSpec

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem captured_mem {k δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ} {Y : Curve × Curve}
    {q : ℝ × ℝ} (hq : q ∈ (boundaryPassage k g.α Y.1).gateContacts (boundaryPassage k g.β Y.2))
    (hcap : p.captures (boundaryPassage k g.α Y.1) (boundaryPassage k g.β Y.2) q) :
    value (Y.1.run q.1) ∈ points p.obsWin := by
  have hz := hcap.1 q.1 ⟨hq.1.1, le_rfl⟩
  have hsub := p.nx.toNest_valid.2.2.2.1.2.2.1
  obtain ⟨z, hz', he⟩ := hsub ⟨_, hz, rfl⟩
  have he' : z = value (Y.1.run q.1) - (g.x : ℂ) := OnePoint.coe_injective he
  rw [p.obsWin_points]
  refine p.hsub_x ⟨z, hz', ?_⟩
  show z + (g.x : ℂ) = value (Y.1.run q.1)
  rw [he']
  ring

end IGBlueprint.Lib.N27_4
