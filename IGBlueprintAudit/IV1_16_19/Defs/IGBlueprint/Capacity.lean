import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.RayFamilies

/-! Copies from `IGBlueprint/Capacity.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def denseList {ι : Type} (U : Window) (z : ι → ℂ) :=
  range z ⊆ points U ∧ points U ⊆ closure (range z)

def SameField {ι Ω : Type} [MeasurableSpace Ω] (b : Background) (k : ℝ)
    (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld b.U) (γ : Ω → ι → Ray) :=
  flowing k ∧ b.fits (.flow k 0 0) ∧ IsProbabilityMeasure P ∧ HasLawOn P h b.law ∧
  ∀ i, RaySample b (.flow k 0 0) P (z i) (θ i) h (fun x => γ x i)

end IGBlueprint

end

end
