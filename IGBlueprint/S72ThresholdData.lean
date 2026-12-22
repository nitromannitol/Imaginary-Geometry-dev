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

def ConeProfile.bankPass (p : ConeProfile) (x : DiskPair)
    (t : ℝ≥0) (B : ConeComparison p x t) (s : Side) (a b : ℝ) :=
  a ∈ s.ray ∧ b ∈ s.ray ∧ a < b ∧
    Disjoint (Ioo a b) (B.word.sites s) ∧
    (∀ v ∈ Ioo a b, B.word.cum s |v| = p.c) ∧
    B.chart '' (realPt '' Ioo a b) ⊆ frontier disc ∧
    (∀ y ∈ B.chart '' (realPt '' Ioo a b), y ∉ closure (pt '' x.1.dom t))

end IGBlueprint
