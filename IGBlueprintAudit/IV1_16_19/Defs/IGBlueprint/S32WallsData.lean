import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S32ContourData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.LensFields

/-! Copies from `IGBlueprint/S32WallsData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Contour

/-- The past is directed from infinity toward z. No absolute time
is part of this observation. -/
def side (c : Contour) (z : ℂ) (e : Side) :=
  let a := Curve.ofFun fun u => if u < 1 then
    pt (c.η (c.through z + e.sign*u/(1-u))) else pole
  e.select a.rev a

def openSide (c : Contour) (z : ℂ) (e : Side) := win (c.side z e).finiteTrace

end Contour

end IGBlueprint

end

end
