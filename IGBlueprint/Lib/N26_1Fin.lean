import IGBlueprint.Lib.N26_1FinPas

/-!
# Node 26.1 from node 22.1 and the passivity of the exit separators

`n26_1_of_passive` has the frozen statement of node 22.1 and one more hypothesis: for `k ≠ 2` the
separator of the exit law is passive. Only the first clause of 22.1 is used (existence and
uniqueness of the law with the exit prescription). For `k = 2` passivity is part of the exit
prescription.

`n26_1_of_core` replaces this hypothesis by the frozen statement of node 21.2 and the comparison
`N22_1Fin.ExistsExit` with the plane pair, from which node 22.1 itself is derived.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin

/-- **Node 26.1 from node 22.1 and passivity.** -/
theorem n26_1_of_passive
    (h22_1 : ∀ (p : Seed) (U : Window) (m : ℂ → ℝ) (_ : p.good) (_ : properData U m),
      (∀ V, exitWindow V U →
        let J := exitJoint p m V U
        (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
        (∀ τ, exitStop V J τ → posterior J τ) ∧
        ∀ O, exitWindow O U → insideCompactly V O →
          HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧
            (PlaneGraph p → ExitGraph p m V O U)) ∧
      (∃ V, Exhausts U V) ∧
      (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
      (PlaneGraph p → ProperGraph p U m))
    (hpas : ∀ k : ℝ, flowing k → k ≠ 2 → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
      ∀ V, exitWindow V U →
        ∀ᵐ x ∂exitJoint (Seed.flow k 0 0) m V U, x.1.passiveTo (x.1.exitTime V))
    (k : ℝ) (hk : flowing k) (U : Window) (m : ℂ → ℝ) (hu : properData U m) :
    let p := Seed.flow k 0 0
    (∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
      let J := exitJoint p m V U
      ∀ τ, GeometricExit V J τ → ∀ g, plateau (closure (points O)) U g 1 →
        BankPosterior J τ (period k) m g) ∧
    ∀ V, Exhausts U V → ∀ J, Maximal p U m V J →
      let Z := fun y : MaxPair U => fun i => (y.1 i).exitPath (V i)
      Recovers (J.restrict {y | divergent U (Z y)}) Z
        (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (V i))) := by
  have hp := flow_good k hk
  have h1 := (h22_1 (Seed.flow k 0 0) U m hp hu).1
  have h2 := main hp hu (fun V hV => (h1 V hV).1) fun V hV => by
    by_cases h : k = 2
    · refine (ae_adm (exitJoint_spec (h1 V hV).1.exists)).mono fun x hx => hx.2.2 ?_
      show 2 - k + fullTurn * 0 / lam k = 0
      rw [h, mul_zero, zero_div]; ring
    · exact hpas k hk h U m hu V hV
  rw [flow_r k hk] at h2
  exact h2

/-- **Node 26.1 from nodes 21.2 and 22.1 and the comparison behind node 22.1.** -/
theorem n26_1_of_core
    (h21_2 : ∀ (p : Seed) (_ : p.good),
      (∃! ν : Measure (WPField p.r), IsWPField ν) ∧ ∃ J, IsEntrance p J)
    (h22_1 : ∀ (p : Seed) (U : Window) (m : ℂ → ℝ) (_ : p.good) (_ : properData U m),
      (∀ V, exitWindow V U →
        let J := exitJoint p m V U
        (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
        (∀ τ, exitStop V J τ → posterior J τ) ∧
        ∀ O, exitWindow O U → insideCompactly V O →
          HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧
            (PlaneGraph p → ExitGraph p m V O U)) ∧
      (∃ V, Exhausts U V) ∧
      (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
      (PlaneGraph p → ProperGraph p U m))
    (hE : ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → properData U m → ∀ V O,
      exitWindow V U → exitWindow O U → insideCompactly V O → ExistsExit p U m V O)
    (k : ℝ) (hk : flowing k) (U : Window) (m : ℂ → ℝ) (hu : properData U m) :
    let p := Seed.flow k 0 0
    (∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
      let J := exitJoint p m V U
      ∀ τ, GeometricExit V J τ → ∀ g, plateau (closure (points O)) U g 1 →
        BankPosterior J τ (period k) m g) ∧
    ∀ V, Exhausts U V → ∀ J, Maximal p U m V J →
      let Z := fun y : MaxPair U => fun i => (y.1 i).exitPath (V i)
      Recovers (J.restrict {y | divergent U (Z y)}) Z
        (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (V i))) := by
  refine n26_1_of_passive h22_1 (fun k hk _ U m hu V hV => ?_) k hk U m hu
  have hp := flow_good k hk
  have hent : IsEntrance (Seed.flow k 0 0) (entrance (Seed.flow k 0 0)) :=
    Classical.epsilon_spec (h21_2 _ hp).2
  obtain ⟨O, hO, hVO⟩ := exists_outer hu hV
  exact passive_of_existsExit hp hent.1.1 hV hO (hE _ U m hp hu V O hV hO hVO)
    fun J J' h h' => ((h22_1 _ U m hp hu).1 V hV).1.unique h h'

end IGBlueprint.Lib.N26_1Fin
