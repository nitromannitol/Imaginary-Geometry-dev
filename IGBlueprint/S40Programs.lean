import IGBlueprint.S40ProgramsData
import IGBlueprint.PlaneSwitches
import IGBlueprint.S25Germ
import IGBlueprint.Lib.N40_2RepFinal
import IGBlueprint.Lib.N40_3FinPerAll

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 40.2. Validation of the construction before the two walls are
given. At every compact observation the integer is grounded locally.
A later survey can compare integer labels between different words. -/
theorem n40_2 (K : ℝ) (p : Seed) (C : Set StrictPlan) (hp : p.sector K)
    (hc : C.Countable) (hv : ∀ u ∈ C, u.valid) :
    (∀ u ∈ C, u.localGraph p) ∧ strictGerm p C ∧
    (∀ᵐ h ∂wpField p.r, ∀ u ∈ C,
      (originRay p u.first h.rep).aligned p (shift h.rep (u.first*p.σ)) ∧
      (u.run p h.rep).proper p u.first) ∧
    ∀ q : ℕ → ℚ, Function.Surjective q → ∀ A ⊆ strictAngles,
      (PlaneDictionary.rational q).dense p A := by
  exact Lib.N40_2Rep.n40_2_rep K p C hp hc hv

/-- 40.3. These are the actual lifts in the same section.
There is no restriction on the contact set of a switching test. -/
theorem n40_3 (K : ℝ) (p : Seed) (C : Set StrictPlan) (hp : p.sector K)
    (hc : C.Countable) (hv : ∀ u ∈ C, u.valid) :
    ∀ᵐ h ∂wpField p.r, ∀ u ∈ C,
      (lowLine p h.rep).between (u.line p h.rep) (highLine p h.rep) := by
  exact Lib.N40_3Fin.n40_3_rep K p C hp hc hv

end IGBlueprint
