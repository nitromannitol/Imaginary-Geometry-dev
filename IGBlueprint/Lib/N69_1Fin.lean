import IGBlueprint.Lib.N69_1FinAsm
import IGBlueprint.Lib.N69_1FinGrs
import IGBlueprint.Lib.N69_1FinCel
import IGBlueprint.Lib.N69_1FinOpc

/-!
# Node 69.1: passage through a common interior contact

`n69_1_of`: **69.1** (`Statement`), from 66.3, 42.2 and 35.3.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The part of 66.3 used by the germs: the ordinary rays are the stems of the banks. -/
theorem stem_used (h66 : Open66_3) : N56_9Fin.Used66_3 := fun K w u hK hw hu => by
  obtain ⟨h1, -, h3⟩ := h66 K w u hK hw hu
  refine ⟨h1, ?_⟩
  filter_upwards [h3] with g hg s
  exact (congrArg (Curve.through · (frontier half)) (hg.1.2 s)).trans (hg.1.1.1 s).2.2

/-- **69.1**. -/
theorem n69_1_of (h66 : Open66_3) (h42 : Open42_2) (h35 : N36_2Fin.Open35_3) : Statement :=
  statement_of h66 h42 gapStep (cellStep_of h42) (germStep_of (stem_used h66)) (openStep_of h66 h35)

end IGBlueprint.Lib.N69_1Fin
