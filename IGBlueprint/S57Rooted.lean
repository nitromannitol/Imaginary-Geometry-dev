import IGBlueprint.S57RootedData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 57.2. The passive opening mark is kept when its weight
vanishes. At a full fusion, condition on the actual prefix. -/
theorem n57_2 (K : ℝ) (hK : narrow K) :
    (∀ s : Side, ∀ u ∈ H, rootedComponents K s u ∧
      (s.rootWord K).branching K) ∧
    ∀ w : Word, w.branching K → ∀ u ∈ H,
      onFusion K w u (fun s h =>
        rootedComponents K s Complex.I ∧
        (rootBanks K s Complex.I h).occupiedAt (-Complex.I⁻¹)
          (fullLift K (s.rootWord K) (-Complex.I⁻¹) (rootSigned K 0 h))) := by
  sorry

/-- 51.4. The subsequent separated cut retains both complete
banks before selecting the cells in the target neighborhood. -/
theorem n51_4 (K : ℝ) (w : Word) (e : BoundaryList) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (he : e.good) (hu : u ∈ H) :
    let d := fun g => fusedAt K w g u
    let c := Fusion.piCut ∘ d
    let field := fun g => (c g).field K g
    let Z := fun g => geometricBanks K .bare (c g).v (field g)
    Conditional (w.field K)
      (fun g => ((d g).code,oneMark (d g).r (c g).index (c g).t,Z g)) id
      (fun z M => ∃ D, coverGraphs K .bare (cis (π/2)) z.2.2 D
         (M.map field) ∧ ∀ B ∈ z.2.2.disks, criticalDisk K (D B)) ∧
    ∀ᵐ g ∂w.field K, (d g).targetGerm (c g) := by
  sorry

end IGBlueprint
