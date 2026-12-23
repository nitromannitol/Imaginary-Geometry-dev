import IGBlueprint.Lib.N79_1RulRsdKno
import IGBlueprint.Lib.N79_1RulRsdHas
import IGBlueprint.Lib.N79_1RulRsdAsm

/-!
# Node 79.1: `SidesStep`

`sidesStep`: for each ray from a rational point there is a mean of the field off the ray, and it has the heights of a flow line on both sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N79_1Rul.Rsd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul.Ray

/-- **The two sides of a ray.** -/
theorem sidesStep : SidesStep := by
  intro p hp _ I hI _ _ second D ⟨h1, h2, h3, hz, hU⟩
  obtain ⟨hRm, N, hNm, hs⟩ := exists_mean hp hI (!second) hz h1 h2 h3 hU (R := D.ray p I (!second)) rfl
  exact ⟨N, ⟨_, N21_3.readSigma_le _ _, hs⟩, sides_of_split hp hI hRm hNm hs (ae_wall hp hI (!second) hz h1 h2 h3 hU)⟩

end IGBlueprint.Lib.N79_1Rul.Rsd
