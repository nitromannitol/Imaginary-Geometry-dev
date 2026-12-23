import IGBlueprint.Lib.N26_1Fin
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N22_1FinExistsExit

/-! # Node 26.1 from node 21.2 -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N26_1Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin

/-- Node 26.1 from node 21.2 -/
theorem n26_1_of
    (h21_2 : ∀ (p : Seed) (_ : p.good),
      (∃! ν : Measure (WPField p.r), IsWPField ν) ∧ ∃ J, IsEntrance p J)
   
    (k : ℝ) (hk : flowing k) (U : Window) (m : ℂ → ℝ) (hu : properData U m) :
    let p := Seed.flow k 0 0
    (∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
      let J := exitJoint p m V U
      ∀ τ, GeometricExit V J τ → ∀ g, plateau (closure (points O)) U g 1 →
        BankPosterior J τ (period k) m g) ∧
    ∀ V, Exhausts U V → ∀ J, Maximal p U m V J →
      let Z := fun y : MaxPair U => fun i => (y.1 i).exitPath (V i)
      Recovers (J.restrict {y | divergent U (Z y)}) Z
        (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (V i))) :=
  n26_1_of_core h21_2 @N22_1Fin.n22_1_of (fun p U m hp hU => N22_1Fin.existsExit p hp U m hU) k hk U m hu

end IGBlueprint.Lib.N26_1Fin
