import IGBlueprint.Lib.N47_2FinLawFin
import IGBlueprint.Lib.N47_2FinLawSpl
import IGBlueprint.Lib.N47_2FinRest
import IGBlueprint.Lib.N47_2FinBan
import IGBlueprint.Lib.N47_2FinPie
import IGBlueprint.Lib.N47_2FinTipAsm

/-!
# Node 47.2: `LawStep` and the statement, from the measurability of the good laws

`lawStep_of_mea`: `LawStep` from `ChtStep`, `WrdStep`, `RestStep` (module `N47_2FinLawSpl`). `statement_of_law`: node 47.2 from `LawStep`
and the two inputs 35.3 and 42.2.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

theorem lawStep_of_mea (h1 : ChtStep) (h2 : WrdStep) (h3 : RestStep) : N47_2Fin.LawStep :=
  lawStep_of fixStep (meaStep_of h1 h2 h3) outStep

theorem statement_of_law (h : N47_2Fin.LawStep) (h35 : Open35_3) (h42 : Open42_2) : N47_2Fin.Statement :=
  statement_of_rest { band := bandStep, walk := walkStep, fill := fillStep, piece := pieceStep, law := h, tip := N47_2FinTip.tipStep } h35 h42

end IGBlueprint.Lib.N47_2FinLaw
