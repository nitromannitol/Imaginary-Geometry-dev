import IGBlueprint.Lib.N79_1FchTop
import IGBlueprint.Lib.N79_1FstHgt

/-!
# Node 79.1, second line: `ForeRunStep` from two open parts

Part 1 is proved (`N79_1FstHgt`), part 3 is not needed (`N79_1FchTop`). Left: the sheet of the second line (`ForeCoverStep`) and the change of fixed seeds (`SeedSwapStep`).
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Fch

theorem foreRunStep_of_two (h2 : N79_1For.ForeCoverStep) (hsw : SeedSwapStep) : N79_1Fog.ForeRunStep :=
  foreRunStep_of_swap N79_1Fst.foreHeightStep h2 hsw

end IGBlueprint.Lib.N79_1Fch
