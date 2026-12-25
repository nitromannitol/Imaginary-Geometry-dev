import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S60ShoreData

/-! Copies from `IGBlueprint/S60LapData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Fusion

def Γ (d : Fusion) :=
  {v ∈ closure half \ {pt 0} | coverIn d.u v ∈ frontier d.cell}

def oldShape (d : Fusion) (Z : BankPair) :=
  d.oneTurn ∧ Z.encloses d.old ∧
    (∀ s, (Z s).start = d.rPlus ∧ (Z s).finish = pole) ∧
    ContinuousOn (coverIn d.u) Z.closed

def oldBanks (d : Fusion) := Classical.epsilon d.oldShape

end Fusion

end IGBlueprint

end

end
