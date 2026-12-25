import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S31NetsData

/-! Copies from `IGBlueprint/S31BanksData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω]

def ordinarySample (P : Measure Ω) (b : Background) (k : ℝ)
    (z : ℂ) (θ : ℝ) (h : Ω → Fld b.U) (a : Ω → Ray) :=
  b.fits (.flow k 0 0) ∧ HasLawOn P h b.law ∧ RaySample b (.flow k 0 0) P z θ h a

end IGBlueprint

end

end
