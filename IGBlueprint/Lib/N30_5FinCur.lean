import IGBlueprint.Lib.N30_5FinTop
import IGBlueprint.Lib.N30_5FinRan
import IGBlueprint.Lib.N30_4FinCur

/-!
# Node 30.5, step `CurrentFull`

`currentFull_of`: the continuation at a current cut, also with complete rays, from the two statements `StartsMeas` and `OwnStops`
of node 30.4 about one ray. The observed pieces are relatively closed in the window (`closedFull`), so a tip off the other
pieces is off their closure, and `N30_4FinCur.starts_far` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint N22_1Fin N25_1Fin

variable {n : ℕ} {d : Survey n}

/-- **The step `CurrentFull`** from node 30.4. -/
theorem currentFull_of (hSM : N30_4Fin.StartsMeas d.p) (hO : N30_4Fin.OwnStops d) : CurrentFull d := by
  intro _ hC ho m Ω _ P r hr
  filter_upwards [N30_4FinCur.starts_far hSM hO hC ho hr.1 hr.2.1, ae_rel (closedFull d m) hr] with x h1 H i s h3 h4
  obtain ⟨hl, ha, hpre⟩ := h3
  refine h1 i s hl h4 fun hc => ?_
  have hin : r.position x i s ∈ points d.b.U :=
    mem_around.1 ((N28_2Fin.walks_of_rg (H.rg i)).inside_at hl le_rfl)
  obtain ⟨ε, hε, hball⟩ := H.off hin (hpre s le_rfl ha)
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hc ε hε
  exact hball y (by rw [← dist_eq_norm, dist_comm]; exact hd) hy

end IGBlueprint.Lib.N30_5Fin
