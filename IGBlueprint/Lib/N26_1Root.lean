import IGBlueprint.S22Data
import IGBlueprint.Capacity
import IGBlueprint.Lib.N26_1Posterior
import IGBlueprint.Lib.N26_1ModeRecovery

/-!
# Node 26.1, Stage 6: Root Assembly (`n26_1_of_exitUnique`)

Combines Stage 4 (`bankPosterior_of_exitUnique`) and Stage 5 (`recovers_indices_of_exitUnique`)
under the sole explicit missing upstream premise `ExitUniquePremise (Seed.flow k 0 0) U m`
(supplied verbatim by `fun V hV => ((n22_1 (Seed.flow k 0 0) U m (flow_seed_good hk) hu).1 V hV).1`
once `IGBlueprint.n22_1` is published).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1

open IGBlueprint

/-- Exact root theorem for Node 26.1 (`IGBlueprint.n26_1`), parameterized only by the sole open
upstream premise `ExitUniquePremise (Seed.flow k 0 0) U m` (from `IGBlueprint.n22_1`). -/
theorem n26_1_of_exitUnique (k : ℝ) (hk : flowing k) (U : Window) (m : ℂ → ℝ)
    (hu : properData U m) (hUniq : ExitUniquePremise (Seed.flow k 0 0) U m) :
    let p := Seed.flow k 0 0
    (∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
      let J := exitJoint p m V U
      ∀ τ, GeometricExit V J τ → ∀ g, plateau (closure (points O)) U g 1 →
        BankPosterior J τ (period k) m g) ∧
    ∀ V, Exhausts U V → ∀ J, Maximal p U m V J →
      let Z := fun y : MaxPair U => fun i => (y.1 i).exitPath (V i)
      Recovers (J.restrict {y | divergent U (Z y)}) Z
        (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (V i))) := by
  refine ⟨fun V O hV hO hVO τ hτ g hg =>
    bankPosterior_of_exitUnique hk hu hV hO hVO hg hUniq hτ,
    fun V hV J hJ => recovers_indices_of_exitUnique hk hu hUniq hV hJ⟩

end IGBlueprint.Lib.N26_1
