import IGBlueprint.S72ConeData
import IGBlueprint.S21Radial

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- Existence, the full-fusion threshold and local comparison
up to the fusion cut. -/
theorem n72_2 (p : ConeProfile) (hp : p.good) :
    ∀ᵐ x ∂p.law, p.before x := by
  sorry

/-- Stabilization of the genuine preterminal bank portions
and simultaneous identification at the negative end. -/
theorem n72_0 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : avoid p.K ≤ p.c) :
    ∀ᵐ x ∂p.law, p.shape x (p.banks x) ∧ p.sourceGerms x ∧ p.lateComparisons x := by
  sorry

theorem n72_1 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    AEMeasurable p.banks p.law ∧
      (∀ᵐ x ∂p.law, p.completed x) ∧
      Conditional p.law p.banks id p.componentLaw := by
  sorry

end IGBlueprint
