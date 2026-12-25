import IGBlueprint.Lib.PrintedP1TailCacc
import IGBlueprint.Lib.PrintedP1TailFinal
import IGBlueprint.Lib.PrintedP1TailLifted
import IGBlueprint.Lib.PrintedP1StopValues

/-!
# The values of the mean given the whole path

The second half of the values, with the Caccioppoli inequality proved, and what follows from it.
-/

set_option autoImplicit false

namespace IGBlueprint.PrintedIV.Tail

/-- The mean has the values of the grounded means away from the later part of the path. -/
theorem printedTailValuesClosure_holds : PrintedTailValuesClosureStmt :=
  printedTailValuesClosure caccioppoli

/-- The mean given the whole path is harmonic off the closure of the path and has these values. -/
theorem printedWholeValuesClosure_holds : PrintedWholeValuesClosureStmt :=
  IGBlueprint.PrintedIV.Whole.printed_wholeValuesClosure printedTailValuesClosure_holds

/-- There are lifts, grounded means and a limit with the law, the lifts at the exits and the values. -/
theorem printedWholeValuesClosureExists_holds :
    IGBlueprint.PrintedIV.Whole.PrintedWholeValuesClosureExistsStmt :=
  IGBlueprint.PrintedIV.Whole.printed_wholeValuesClosure_exists printedTailValuesClosure_holds

/-- The values at a stopping time on the event that it is past every exit time. -/
theorem printedStopValues_holds : PrintedStopValuesStmt :=
  printedStopValues caccioppoli

end IGBlueprint.PrintedIV.Tail
