import IGBlueprint.Lib.N64_7FinRot
import IGBlueprint.Lib.N64_8FinRgs
import IGBlueprint.Lib.N66_3FinUsdTrf

/-!
# Node 64.7: rooted area past and injectivity

`n64_7_of`: the statement. It needs the clause `nestedPlain` of `rooted`.

Inputs: 34.2, 34.3, 34.4, 35.3 (through 49.2 with `nestedPlain`), 47.2, the first clause of 50.2, and 63.7. The nodes 57.2, 64.4 and 64.5 are used through
their proofs from these inputs. 64.6 is not a hypothesis. The nodes 63.5, 66.3 and 67.1 are not hypotheses; from the files of 66.3 only `Inp.dbl_ae` is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib

/-- There is no double region at the root path after the fusion. -/
theorem noDbl (hi : N66_3Fin.Inp) : NoDbl := fun _ _ _ hK hw hu => hi.dbl_ae hK hw hu

/-- **Node 64.7, rooted area past and injectivity**. -/
theorem n64_7_of (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h35 : Open35_3) (h47 : N47_2Fin.Statement)
    (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) :
    ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, rootedPastOf (fusedAt K w g u) (blockN (fusedAt K w g u)) :=
  have hi : N66_3Fin.Inp := ⟨h35, h47, h50, h63⟩
  statement_of_steps rootStep detStep mapStep N64_8Fin.roughStep (noDbl hi) h2 h3 h4 h35 h47 hi.h57 h63 hi.h64

/-- **64.7 for each filling with the clauses `rooted` and `nestedPlain`**, not only for the chosen one. -/
theorem n64_7_fill (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h35 : Open35_3) (h47 : N47_2Fin.Statement)
    (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H)
    (G : Side → HGraph) (hG : ∀ s, rooted K s (G s) ∧ nestedPlain K s (G s)) :
    ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      rootedPastOf d ((G (Fusion.side d) (Fusion.unsigned d)).map (Fusion.chart d)) := by
  have hu' : ∀ s : Side, ∀ᵐ h ∂s.rootLaw K, G s h = rootFillN K s h := fun s =>
    N49_2Fin.n49_2_unique h2 h3 h4 h35 K s hK _ _ (hG s) (N49_2Fin.n49_2_repaired h2 h3 h4 h35 K s hK).2.1
  filter_upwards [n64_7_of h2 h3 h4 h35 h47 h50 h63 K w u hK hw hu, N57_2Fin.avg_ae h35 hK hw hu hu'] with g a b
  show rootedPastOf _ ((G _ _).map _)
  rw [b]; exact a

example (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h35 : Open35_3) (h47 : N47_2Fin.Statement)
    (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) : Statement := n64_7_of h2 h3 h4 h35 h47 h50 h63

end IGBlueprint.Lib.N64_7Fin
