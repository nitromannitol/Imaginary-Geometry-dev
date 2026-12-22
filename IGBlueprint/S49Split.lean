import IGBlueprint.S49SplitData
import IGBlueprint.PreSlit
import IGBlueprint.Lib.N49_3Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 49.3. All cuts of a prescribed branch. Two interior
targets can be tested without conditioning on agreement of
their two prefixes. -/
theorem n49_3 (K : ℝ) (w : Word) (hK : narrow K) (hw : w.branching K) :
    (∀ v ∈ closure half, ∀ᵐ g ∂w.field K, (targetBranch K w v g).splitLaw) ∧
    ∀ u ∈ H, ∀ v ∈ H, ∀ᵐ g ∂w.field K,
      let c : Fusion := ⟨K,w,u,g⟩
      let d : Fusion := ⟨K,w,v,g⟩
      c.valid ∧ d.valid ∧ (c.past = d.past → c.cell = d.cell) := by
  exact Lib.N49_3Fin.n49_3 K w hK hw

end IGBlueprint
