import IGBlueprint.S79Gaussian
import IGBlueprint.S80Clock
import IGBlueprint.Lib.GaMeasurable79
import IGBlueprint.Lib.N79_1Lwc
import IGBlueprint.Lib.N80_4FinEnt
import IGBlueprint.Lib.N80_4FinExt
import IGBlueprint.Lib.N80_4FinRot

/-!
# Node 80.4 from the nodes 79.1, 80.1, 80.2, 80.3

`n80_4_of_nodes`: the reduction `n80_4_of` with all its pieces filled in.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_4Fin

/-- The text of node 80.4. -/
def Stm80_4 : Prop :=
  ∀ (p : PairParameters) (M : OuterObservation) (_hp : p.good) (_hM : M.good) (_hm : M.matched p),
    ∃ s₀ : ℝ, ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut), s₀ ≤ s 0 →
      selectedTransitions p M s μ →
      ∃ R : Measure (markedHistory M), unselectedEntrance p M s μ R ∧
        ∃! ζ : Measure ℝ, (∀ c : ℝ, ζ (Icc (-c) c) < ⊤) ∧
          gaussianSteps p s ζ (R.map Prod.fst)

/-- **Node 80.4** from the nodes 79.1, 80.1, 80.2 and 80.3. -/
theorem n80_4_of_nodes (h791 : type_of% @IGBlueprint.n79_1) (h801 : type_of% @IGBlueprint.n80_1)
    (h802 : type_of% @IGBlueprint.n80_2) (h803 : type_of% @IGBlueprint.n80_3) : Stm80_4 :=
  fun p M hp hM hm => Root80_4.n80_4_of h791 h801 h802 h803 Root80_4.entrance p M hp hM hm
    (N79_1Lwc.lawCode p) (Root80_4.fieldExtension_of_law p hp) QMeas.edgeAngle_borel
    fun μ h1 h2 => (N79_1Lwc.lawCode p μ h1 h2).1

end IGBlueprint.Lib.N80_4Fin

#print axioms IGBlueprint.Lib.N80_4Fin.n80_4_of_nodes
