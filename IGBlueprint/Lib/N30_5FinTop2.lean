import IGBlueprint.Lib.N30_5FinCur
import IGBlueprint.Lib.N30_5FinMk
import IGBlueprint.Lib.N30_5FinCod
import IGBlueprint.Lib.N30_5FinFld
import IGBlueprint.Lib.N30_5FinRanLat
import IGBlueprint.Lib.N30_5FinHel
import IGBlueprint.Lib.N30_5FinFam
import IGBlueprint.Lib.N30_5FinMov
import IGBlueprint.Lib.N30_5FinCtd
import IGBlueprint.Lib.N30_4FinCap
import IGBlueprint.Lib.N30_4FinIni

/-!
# Node 30.5 from the frozen 30.4 and three open steps

`n30_5_of_three`: the frozen conclusion of node 30.5 from the frozen node 30.4, the step `RelMixed` (integers of geometric
schedules with complete rays) and the two statements `StartsMeas` and `OwnStops` of node 30.4 about one ray. All other steps
are proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω}

/-- **Node 30.5 from the steps which remain.** -/
theorem n30_5_of_three (h4 : Input30_4) (hSM : N30_4Fin.StartsMeas d.p) (hO : N30_4Fin.OwnStops d) (hMix : RelMixed d)
    (hr : r.legal P) (he : r.escapes P) : r.terminal P :=
  n30_5_of_steps h4 N30_4Fin.capExists (N30_4FinCur.currentStarts_of hSM hO) (N30_4Fin.initialReads d) (markedOn d)
    (closedFull d m) (currentFull_of hSM hO) (fieldFull_of d m (markedOn d m)) (codeFull d m) hMix
    (N30_5FinHel.relHeld d) familyLaw (familyMove d m) (containedOf d m) (planeLattice d m) hr he

end IGBlueprint.Lib.N30_5Fin
