import IGBlueprint.Lib.N44_2FinAsm
import IGBlueprint.Lib.N44_2FinEsy
import IGBlueprint.Lib.N44_2FinEdz
import IGBlueprint.Lib.N44_2FinTar
import IGBlueprint.Lib.N27_6Fin
import IGBlueprint.Lib.N43_5Fin

/-!
# Node 44.2: all prescribed target projections above eight

`n44_2_of`: the node, from 25.6 and from 35.3. `n44_2_edge`: the projections to the boundary targets,
which do not use 35.3.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)

/-- The steps of the node. -/
theorem all_steps (h25 : R25.Repaired25_6) : All := ⟨edge_of h25 N27_6Fin.n27_6, endStep, targetStep, lastStep, physStep⟩

/-- **The projections to the boundary targets**, without 35.3. -/
theorem n44_2_edge (h25 : R25.Repaired25_6) {K : ℝ} {w : Word} {e : ℝ} (hK : 8 ≤ K) (hw : w.twoEnded K) (he : e ≠ 0) :
    ∀ᵐ h ∂w.field K, (highFill K w h).projectsTo half (realPt e) (boundaryTarget K w e h) := by
  have h27 := N27_6Fin.n27_6
  have h43 := N43_3Fin.n43_3_of h25 h27
  have h44 := N43_4Fin.n43_4
  exact edge_of h25 h27 h43 h44 N43_5Fin.n43_5 K w _ hK hw (good_fill h43 h44 hK hw) e he

/-- **Node 44.2**, from 25.6 and from 35.3. -/
theorem n44_2_of (h25 : R25.Repaired25_6) (h35 : Open35_3) : Statement := by
  have h27 := N27_6Fin.n27_6
  have h43 := N43_3Fin.n43_3_of h25 h27
  have h44 := N43_4Fin.n43_4
  exact of_steps (all_steps h25) h43 h44 N43_5Fin.n43_5 h35

end IGBlueprint.Lib.N44_2Fin
