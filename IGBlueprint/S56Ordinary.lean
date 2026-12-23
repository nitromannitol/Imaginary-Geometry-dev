import IGBlueprint.S56OrdinaryData
import IGBlueprint.Lib.N56_7Fin
import IGBlueprint.Lib.N56_10Fin
import IGBlueprint.Lib.N56_6Fin
import IGBlueprint.S53Dual

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 56.6. In the disk use all gaps for the interior maximum.
The probability assertions on the circle concern sided starts. -/
theorem n56_6 (k ρ μ : ℝ) (hk : flowing k) (hr : -2 < ρ) :
    let r := (ρ+2)*lam k
    let M := sourceMax k r
    (∀ᵐ a ∂wpLaw k ρ μ, planeLevels k r a) ∧
    (∀ w, ∀ v ∈ Icc 0 fullTurn, ∀ᵐ a ∂OneRadial k ρ (-μ) w v, diskMultiplicity a M) ∧
    ordinaryCircle k ρ (-μ) M := by
  exact Lib.N56_6Fin.n56_6 k ρ μ hk hr

/-- 56.7. The event includes the case of no original points. -/
theorem n56_7 (q ρ μ w v : ℝ) (hv : sidedStart v)
    (hq : (flowing q ∧ -2 < ρ) ∨ (narrow q ∧ crit q < ρ)) :
    0 < OneRadial q ρ μ w v {a | a.circleBound 1} := by
  exact Lib.N56_7Fin.n56_7 q ρ μ w v hv hq

/-- 56.10. Examples for (3.19) and (4.4). -/
theorem n56_10 (w v : ℝ) (hv : sidedStart v) :
    sourceMax 3 (lam 3/2) = 3 ∧ twoPeaks 3 (-3/2) w v 2 ∧
    bankJ 5 (-4/3) = 4 ∧ intrinsicMax 5 = 2 ∧ twoPeaks 5 (-4/3) w v 3 := by
  exact (Lib.N56_10Fin.n56_10_of_53_4 n53_4) w v hv

end IGBlueprint
