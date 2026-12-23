import IGBlueprint.Lib.Stm29_9
import IGBlueprint.Lib.N29_9FinCore
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.S28ReturnsData
import IGBlueprint.S29ThreeData

/-!
# Node 29.9, three source angles

`n29_9_of`: the frozen statement of node 29.9 from the frozen statement of node 28.2.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace IGBlueprint.Lib.N29_9Fin
open IGBlueprint IGBlueprint.Lib

/-- **Three source angles**, from the frozen statement of node 28.2. -/
theorem n29_9_of (h282 : type_of% @IGBlueprint.n28_2) : IGBlueprint.Lib.Stm.n29_9 := by
  intro Ω _ p P θ h γ hp hk hl h₁ h₂ hr hg
  obtain ⟨e, j, S⟩ := exists_smp3 hp hk hg
  obtain ⟨R, γ', hR, hRe, hstd, S'⟩ := exists_std3 S
  have h275 : type_of% @IGBlueprint.n27_5 := N27_5Closed.n27_5
  have H := core (N29_2Closed.n29_1_of @h275 @h282) (N29_2Closed.n29_2_of @h275 @h282)
    (N29_5Closed.n29_5_of @h275 @h282) (N29_8Plane.plane_graphs_all @h275 @h282) S' hstd hl h₁ h₂ hr
  refine of_standard hR ?_ H
  filter_upwards [S.seq, ae_of_ae_map hR.aemeasurable S'.seq, hRe] with x a1 a2 a3
  funext k
  rw [a2 k, a1 k, a3]
  rfl

end IGBlueprint.Lib.N29_9Fin
