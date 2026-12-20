import IGBlueprint.S22Data
import IGBlueprint.Lib.N22_1Restrict
import IGBlueprint.Lib.N22_1Exhaust
import IGBlueprint.Lib.N22_1MaxGraph

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Exact frozen root assembly from local uniqueness and graph recovery.
All three posterior, consistency, and maximal clauses follow from
the already proved generic compact-exit restriction machinery. -/
theorem n22_1_assemble (p : Seed) (U : Window) (m : ℂ→ℝ) (hp : p.good) (hU : properData U m)
    (hLocal : ∀ V,exitWindow V U→∃! J : Measure (ExitPair U),ExitPrescription p m V J)
    (hGraph : ∀ V O,exitWindow V U→exitWindow O U→insideCompactly V O→PlaneGraph p→ExitGraph p m V O U) :
    (∀ V, exitWindow V U →
      let J := exitJoint p m V U
      (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
      (∀ τ, exitStop V J τ → posterior J τ) ∧
      ∀ O, exitWindow O U → insideCompactly V O →
        HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧ (PlaneGraph p → ExitGraph p m V O U)) ∧
    (∃ V, Exhausts U V) ∧
    (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
    (PlaneGraph p → ProperGraph p U m) := by
  have hSpec (V : Window) (hV : exitWindow V U) : ExitPrescription p m V (exitJoint p m V U) :=
    Classical.epsilon_spec (hLocal V hV).exists
  have hCons (V O : Window) (hV : exitWindow V U) (hO : exitWindow O U)
      (hVO : insideCompactly V O) :
      HasLawOn (exitJoint p m O U) (exitRestrict V) (exitJoint p m V U) := by
    have hVO' : points V⊆points O := subset_closure.trans hVO.2
    have hR := exitPrescription_restrict (hSpec O hO) hU.2.2.2.2 hV.1 hVO'
    obtain ⟨J,hJ,hUnique⟩ := hLocal V hV
    exact ⟨aemeasurable_exitRestrict (V:=V) (hSpec O hO),
      (hUnique _ hR).trans (hUnique _ (hSpec V hV)).symm⟩
  have hEx : ∃ V,Exhausts U V := exists_exhausts hU.2.1 hU.2.2.1
  have hMax (V : ℕ→Window) (hV : Exhausts U V) : ∃! J,Maximal p U m V J :=
    maximal_of_consistent hV.1 (fun n=>exitJoint p m (V n) U)
      (fun n=>hSpec _ (hV.1 n).1)
      (fun n=>hCons _ _ (hV.1 n).1 (hV.1 (n+1)).1 (hV.1 n).2)
  refine ⟨?_,hEx,hMax,?_⟩
  · intro V hV
    exact ⟨hLocal V hV,fun τ=>posterior_of_exit (hSpec V hV),fun O hO hVO=>
      ⟨hCons V O hV hO hVO,hGraph V O hV hO hVO⟩⟩
  · intro hPG
    let V := exhauster U
    have hV : Exhausts U V := Classical.epsilon_spec hEx
    have hJ : Maximal p U m V (maximal p U m) := Classical.epsilon_spec (hMax V hV).exists
    exact maximal_graph_of_local hp hU.1.1
      (fun n=>subset_closure.trans (hV.1 n).1.2.2.2)
      (fun n=>exitJoint p m (V n) U) hJ.2.2
      (fun n=>hGraph _ _ (hV.1 n).1 (hV.1 (n+1)).1 (hV.1 n).2 hPG)

end IGBlueprint.Lib.N22_1
