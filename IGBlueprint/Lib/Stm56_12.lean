import IGBlueprint.S56ExamplesData
import IGBlueprint.S05

/-! The statement of node 56.12 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 56.12. -/
abbrev n56_12 : Prop :=
  ∀ (k a β w v : ℝ) (hk : flowing k) (hv : sidedStart v),
    let p := diskFlow k a β
    p.a = a ∧ p.r = fullTurn*(a-chi k) ∧ (p.good ↔ chi k < a) ∧
    (diskFlow k 0 β).ρ = k-6 ∧ k-6 < -2 ∧
    let x := 3*chi 3/2
    let s := diskFlow 3 x β
    s.ρ = -3/2 ∧ s.r/chi 3 = π ∧ (Seed.flow 3 x β).r/chi 3 = 5*π ∧
    2*lp 3/chi 3 = 3*π ∧ 5*π*chi 3/lam 3-2 = 1/2 ∧
    (∀ᵐ a ∂OneRadial 3 s.ρ (-s.μ) w v,
      dimH (a.originalLevel 1) = ENNReal.ofReal (5/6)) ∧
    ∀ᵐ c ∂adjLaw 3 0 (1/2), c.openTrace ⊆ half

end IGBlueprint.Lib.Stm
