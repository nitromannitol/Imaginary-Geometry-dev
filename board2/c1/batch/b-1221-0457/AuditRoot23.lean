import IGBlueprint.S23
import IGBlueprint.Lib.N23_1Root

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- The proposed S23 root body, typed with the literal frozen statement of n23_1 (copied verbatim
from IGBlueprint/S23.lean); the premise is the uniqueness clause of the original n22_1. -/
theorem n23_1_root_check (p : Seed) (hp : p.good) (hq : p.q < 4) :
    (∀ᵐ e ∂p.rayLaw, ∀ T, e.ordinaryTo T) ∧
    (∀ U V m, properData U m → exitWindow V U →
      ∀ᵐ x ∂exitJoint p m V U, x.1.ordinaryTo (x.1.exitTime V)) ∧
    (∀ s : Side, ∀ x ∈ insert (0 : ℝ) s.ray,
      let L := chordal p.q (.one s x p.ρ)
      (∀ᵐ c ∂L, c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0})) ∧
      ∀ y : ℝ, y ≠ 0 → ∀ᵐ c ∂L, y ∉ c.realTrace) ∧
    ∀ w g, g ∈ Icc (0 : ℝ) fullTurn → ∀ y ∈ circle, y ≠ cis w →
      ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w g, y ∉ range r.tip := by
  exact Lib.N23_1.n23_1_of_exitWitness p hp hq
    (Lib.N22_1.exitWitness_of_unique p hp fun U V m hU hV => ((n22_1 p U m hp hU).1 V hV).1)

/-- Same type as the frozen n23_1. -/
example : type_of% @IGBlueprint.n23_1 = type_of% @n23_1_root_check := rfl

-- Expected: sorryAx enters only through the still-open frozen n22_1 premise.
#print axioms n23_1_root_check

end IGBlueprint
