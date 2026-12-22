import IGBlueprint.Lib.Stm27_3
import IGBlueprint.Lib.N27_3FinBdd
import IGBlueprint.Lib.N27_3K1
import IGBlueprint.Lib.N27_3K7
import IGBlueprint.Lib.N27_3K8
import IGBlueprint.Lib.N27_3K9
import IGBlueprint.Lib.N27_3K13

/-!
# Node 27.3: the assembly

`n27_3_of`: the frozen statement of node 27.3 from the second clause of node 27.1 (`ShrinkingTrials`). Two cut rays
are compared with the two lines of one gate (`N27_3Fin.bddCuts`). First contacts and persistence are proved in proper windows
(`N27_3K13`, `N27_3K7`) and carried to every background (`N27_3K8`); short helpers follow (`N27_3K9`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N27_3Final

open IGBlueprint IGBlueprint.Lib.N27_3Fin

/-- First contacts and persistence in every background. -/
theorem rules {k : ℝ} (hk : flowing k) (b : Background) :
    FirstRule k b ∧ Persist k b :=
  N27_3K8.plane_transfer hk (N27_3K13.firstRule_of_cuts hk fun _ hT => bddCuts hk hT)
    (fun U m hU => N27_3K7.persist_proper hk (N27_3K1.jointLawM hk) U m hU) b

/-- **Node 27.3** from the second clause of node 27.1. -/
theorem n27_3_of (hS : ∀ k, flowing k → ShrinkingTrials k) : IGBlueprint.Lib.Stm.n27_3 := by
  intro k hk
  refine ⟨N27_3K9.short_helpers hk (hS k hk) (fun b => (rules hk b).1)
    (fun b => (rules hk b).2), ?_⟩
  intro Ω _ b P z θ h γ hf
  filter_upwards [(rules hk b).1 P z θ h γ hf, (rules hk b).2 P z θ h γ hf] with x h1 h2
  exact ⟨h1, h2⟩

end IGBlueprint.Lib.N27_3Final
