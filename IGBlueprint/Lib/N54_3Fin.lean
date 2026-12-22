import IGBlueprint.Lib.Stm54_3
import IGBlueprint.Lib.N54_3FinHit
import IGBlueprint.Lib.N54_3FinZer

/-!
# Node 54.3: additional incidence of the opposite bank

`walls_step`: step 4. `n54_3`: the statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N54_3Fin

open IGBlueprint

/-- **Step 4.** -/
theorem walls_step {p : Seed} (hp : p.good) (hk : p.q < 4) : WallSmp p := by
  choose S hS using fun α => N40_3Fin.exists_wall hp hk α
  exact ⟨planeVersion p, S, ⟨N40_2Rep.planeVersion_spec hp hk, fun α => (hS α).1⟩, (hS _).2.and (hS _).2⟩

/-- **Node 54.3.** -/
theorem n54_3 : IGBlueprint.Lib.Stm.n54_3 :=
  n54_3_from (fun _ h => hits_step h) (fun _ hp hk => zero_one_step hp hk) fun _ hp hk => walls_step hp hk

end IGBlueprint.Lib.N54_3Fin
