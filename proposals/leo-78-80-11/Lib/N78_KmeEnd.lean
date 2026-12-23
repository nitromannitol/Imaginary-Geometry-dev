import IGBlueprint.Lib.N78_KmcFin
import IGBlueprint.Lib.N78_Kme
import IGBlueprint.Lib.N78_Thn

/-!
# Node 78.1: the mean of the field, without hypotheses

`thin_trace`, `measurable_flowMean`, `flowMean_stopped` in the words of the other group.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set

namespace IGBlueprint.Lib.N78_Kme

open IGBlueprint IGBlueprint.E3

theorem flowMean_stopped (q : ℝ) (hq : 0 < q) (hq4 : q < 4) (w : Word) (hw : w.ready) (S : Set Sph) (hS : IsClosed S) :
    StoppedMean q w S (flowMean q w) :=
  flowMean_stopped_thin N78_Thn.thinTraceStep flowMeas q hq hq4 w hw S hS

end IGBlueprint.Lib.N78_Kme
