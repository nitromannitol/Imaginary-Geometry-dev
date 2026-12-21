import IGBlueprint.S26Inverse
import IGBlueprint.Lib.N26_1Root

/-! Verification probe for Node 26.1 (`IGBlueprint.Lib.N26_1.n26_1_of_exitUnique`).
Verifies:
1. `N26_1Root` is completely acyclic with respect to `IGBlueprint.S26Inverse`.
2. `n26_1_of_exitUnique` has the exact type of `IGBlueprint.n26_1` parameterized only by
   `ExitUniquePremise (Seed.flow k 0 0) U m`.
3. Only standard axioms `{propext, Classical.choice, Quot.sound}` appear. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.ProbeN26_1

theorem n26_1_signature_match (k : ℝ) (hk : flowing k) (U : Window) (m : ℂ → ℝ)
    (hu : properData U m)
    (hUniq : Lib.N26_1.ExitUniquePremise (Seed.flow k 0 0) U m) :
    let p := Seed.flow k 0 0
    (∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
      let J := exitJoint p m V U
      ∀ τ, GeometricExit V J τ → ∀ g, plateau (closure (points O)) U g 1 →
        BankPosterior J τ (period k) m g) ∧
    ∀ V, Exhausts U V → ∀ J, Maximal p U m V J →
      let Z := fun y : MaxPair U => fun i => (y.1 i).exitPath (V i)
      Recovers (J.restrict {y | divergent U (Z y)}) Z
        (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (V i))) :=
  Lib.N26_1.n26_1_of_exitUnique k hk U m hu hUniq

#print axioms IGBlueprint.Lib.N26_1.n26_1_of_exitUnique
#print axioms IGBlueprint.ProbeN26_1.n26_1_signature_match

end IGBlueprint.ProbeN26_1
