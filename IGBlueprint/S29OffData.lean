import IGBlueprint.RegularStarts

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def OffRay.allowedCrossings (a : OffRay) (p : Seed) :=
  (∀ z ∈ a.passage.selfCrossings, ∃ j : ℤ, j ≠ 0 ∧
    a.u z.1 = deck j (a.u z.2) ∧ |(j : ℝ)| * p.r < period p.q) ∧
  (0 ≤ p.A → a.passage.selfCrossings = ∅)

def crossingBound (k α : ℝ) :=
  let J := ⌈(2*lam k - π*chi k)/period k⌉₊
  let M := ⌈period k/(fullTurn*(chi k+α))⌉₊
  2*M*(M-1)*(J+1+M) + Nat.choose (M+1) 2*(1+6*(J+1))

end IGBlueprint
