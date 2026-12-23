import IGBlueprint.Lib.N78_XoneFin
import IGBlueprint.Lib.N78_XoneCut
import IGBlueprint.Lib.N78_XoneDet
import IGBlueprint.Lib.N78_XoneMea
import IGBlueprint.Lib.N78_XoneGeo
import IGBlueprint.Lib.N81_2FinXon

/-!
# 78.1: a later pass of the lift, a nonzero number of turns away, is a pinch point

The step of the single tips at almost every capacity, without hypotheses, and the clause of 81.2 which rests on it.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_XoneFin

theorem xoneStep : N81_2Fin.XoneStep := later_of N78_XoneCut.cutStep detStep N78_XoneMea.measStep geomStep

#print axioms xoneStep

end IGBlueprint.Lib.N78_XoneFin
