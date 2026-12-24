import IGBlueprint.Lib.N11_4ArvJoin
import IGBlueprint.Lib.N11_4Avt
import IGBlueprint.Lib.N11_4Avc
import IGBlueprint.Lib.N11_4Avg
import IGBlueprint.Lib.N11_4AvrRoot

/-!
# Node 11.4: the arrival of the free chord, without hypotheses
-/

set_option autoImplicit false

namespace IGBlueprint
namespace Lib.N11_4Arv

theorem designAt_free : DesignAt .free :=
  designAt_free_of_four N11_4Avt.topStep N11_4Avc.chartStepA N11_4Avg.gateStepA roomStepA

/-- The arrival comparison at `free`, with locality. -/
theorem arrivalAt_free : ArrivalAt .free := arrivalAt_of_design designAt_free

/-- The arrival comparison at `free`. -/
theorem arrivalStmtAt_free : ArrivalStmtAt .free := arrivalStmtAt_of_design designAt_free

end Lib.N11_4Arv
end IGBlueprint
