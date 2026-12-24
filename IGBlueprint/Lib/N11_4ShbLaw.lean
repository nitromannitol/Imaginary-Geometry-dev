import IGBlueprint.Lib.N11_4ShbRoot
import IGBlueprint.Lib.N11_4ShbFns
import IGBlueprint.Lib.N11_4Shj
import IGBlueprint.Lib.N11_4ShmEnv
import IGBlueprint.Lib.N11_4ShmTop
import IGBlueprint.Lib.N11_4ShlEnd
import IGBlueprint.Lib.N11_4Srk

/-! # Node 11.4, the middle of the two walks: the arc is drawn by the rule

`lawPartA`: all parts of `N11_4ShbDef` are proved, so `LawPartA` holds for both walks. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Shb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- **All parts of `LawPartA`.** -/
theorem parts (i : Bool) (k : ℝ) (p : Profile) : Parts i k p where
  env := N11_4Shm.envStep i k p
  ded := N11_4Shj.dedStep i k p
  follow := N11_4Shj.followStep i k p
  fresh := N11_4Shl.markStep_fresh i k p
  launch := N11_4Shl.markStep_launch i k p
  fine := fineStep i k p
  prog := N11_4Srk.progStep i k p
  keep := N11_4Shm.keepStep i k p

/-- **The arc is drawn by the rule.** -/
theorem lawPartA (i : Bool) (k : ℝ) (p : Profile) : LawPartA i k p := lawPart_of (parts i k p)

end IGBlueprint.Lib.N11_4Shb
