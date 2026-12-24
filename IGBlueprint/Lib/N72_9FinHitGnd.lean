import IGBlueprint.Lib.N72_9FinHit
import IGBlueprint.Lib.N72_8FinClosed
import IGBlueprint.Lib.N33_2_MarkedSplit
import IGBlueprint.S25Interior
import IGBlueprint.S34Cells
import IGBlueprint.S34Inward
import IGBlueprint.S35Targets
import IGBlueprint.S42First

/-!
# Node 72.9, `HitStep`: from the ground inputs

`ridStep`: the banks ride, from the held banks of 72.8. `hitStep_ground`: **`HitStep`** from the ground inputs of 72.1, 72.7 and 72.8, all of which are nodes proved elsewhere.
`hitStep_of_46`: only 46.1 is left as a hypothesis; the other inputs are theorems of this tree.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9FinHit
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_9Fin IGBlueprint.Lib.N72_8Fin

section Inputs

variable (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
  (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
include hs h2 h3 h4 h25 h35 h42 h46

/-- **The banks ride at all their inner times**, for each good profile. -/
theorem rid_of {p : ConeProfile} (hp : p.good) (hr : p.a₀ ≤ p.r) :
    ∃ C, Rig (dual p.K) C ∧ ∀ᵐ x ∂p.markedLaw, ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, Rid C p x s (p.banks x s) t := by
  obtain ⟨C, hC⟩ := exists_rig (N47_2Fin.dual_flowing hp.1)
  have o := rest hs h2 h3 h4 h25 h35 h42 h46
  refine ⟨C, hC, ?_⟩
  have h := allHeldC hs h2 h3 h4 h25 h35 h42 h46 ridOfSeen (Tp.seamStep hs h2 h3 h4 h25 h35 h42 h46 o) (Tp.innerStep hs h2 h3 h4 h25 h35 h42 h46 o) mirStep' hC hp hr
    (fun _ _ => univ) fun _ _ _ _ _ => ae_of_all _ fun _ => mem_univ _
  exact h.mono fun x h s => (h s).inner

theorem ridStep : RidStep :=
  rid_of hs h2 h3 h4 h25 h35 h42 h46 (Cut.ex_good (r := period (dual 8)/2) (by linarith [Cut.period_pos])) le_rfl

/-- **`HitStep`** from the ground inputs. -/
theorem hitStep_ground : N72_9Fin.HitStep := hitStep_of_rid (n72_7_top hs h2 h3 h4 h25 h35 h42 h46) (ridStep hs h2 h3 h4 h25 h35 h42 h46)

end Inputs

/-- **`HitStep`** from 46.1 alone. -/
theorem hitStep_of_46 (h46 : type_of% @IGBlueprint.n46_1) : N72_9Fin.HitStep :=
  hitStep_ground N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 h46

end IGBlueprint.Lib.N72_9FinHit
