import IGBlueprint.S72ConeData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def upperConeExample : ConeProfile := ⟨8,2*period (dual 8),0,.bare,π⟩
def boundaryConeExample : ConeProfile := ⟨8,period (dual 8)/2,0,.bare,π⟩

def halfPlaneCone (K α β : ℝ) : ConeProfile :=
  ⟨K,period (dual K)-2*π*α,β,.bare,π⟩

/-- A pass on an old outer bank: an open interval of the circle on the ray beyond the marks. From the
near end of the interval to the pole there is no further mark, and the sum is `c` all along. -/
def ConeComparison.OuterPass {p : ConeProfile} {x : DiskPair} {t : ℝ≥0} (B : ConeComparison p x t)
    (s : Side) (a b : ℝ) :=
  a ∈ s.ray ∧ b ∈ s.ray ∧ a < b ∧
    (∀ v ∈ s.ray, min |a| |b| < |v| → v ∉ B.word.sites s ∧ B.word.cum s |v| = p.c) ∧
    B.chart '' (realPt '' Ioo a b) ⊆ frontier disc

end IGBlueprint
