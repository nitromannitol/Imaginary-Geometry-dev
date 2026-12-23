import IGBlueprint.S56CircleData
import IGBlueprint.Lib.N56_4Fin
import IGBlueprint.S53Dual
import IGBlueprint.Lib.N56_1Fin
import IGBlueprint.S46Dual
import IGBlueprint.Lib.N56_5Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 56.1. The other initial side follows by reflection and
reversal of the finite drift. -/
theorem n56_1 (K ρ μ : ℝ) (hK : 8 ≤ K) (hr : crit K < ρ) :
    highCircle K ρ μ := by
  exact (Lib.N56_1Fin.n56_1_of_n46_3 n46_3) K ρ μ hK hr

/-- 56.4. Simultaneous a.s. upper bound, and a positive chance
for each exact level. These have different quantifiers. -/
theorem n56_4 (K r μ : ℝ) (hK : narrow K)
    (hr : r ∈ Ioo (period (dual K)/2) (2*lam K)) :
    lowCircle K (r/lam K-2) μ := by
  exact (Lib.N56_4Fin.n56_4_of_53_4 n53_4) K r μ hK hr

/-- 56.5. Quotient observation is in the signed convention of
Seed.counter. The disk coordinate is obtained by inversion. -/
theorem n56_5 (K α β : ℝ) (hK : 4 < K) (ha : α ≤ -3*chi (dual K)/2) :
    let p := Seed.counter K α β
    p.good ∧ p.r = -fullTurn*(chi (dual K)+α) ∧
    crit K ≤ p.ρ ∧ p.μ = β/Real.sqrt K ∧
    PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
    (∀ U m, properData U m → ProperGraph p U m ∧
      ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U) ∧
    (crit K < p.ρ → counterAllSpectra K p.ρ p.μ) := by
  exact (Lib.N56_5Fin.n56_5_of_nodes n46_3 n53_4) K α β hK ha

end IGBlueprint
