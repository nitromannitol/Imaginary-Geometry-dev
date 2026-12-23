import IGBlueprint.Lib.N46_1Join
import IGBlueprint.Lib.N46_1ArmOrder

/-!
# Node 46.1 from the cited nodes

The order of the two arms is read from the regular pair (`arm_order`), so nothing but the cited nodes
is left in `n46_1_of_order`.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N46_1

open IGBlueprint MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-- **Node 46.1** from the cited nodes alone. -/
theorem n46_1_of_nodes (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (h19 : type_of% @IGBlueprint.n19_2) (h29 : type_of% @IGBlueprint.n29_12)
    (h27 : type_of% @IGBlueprint.n27_3) (h275 : type_of% @IGBlueprint.n27_5)
    (h432 : type_of% @IGBlueprint.n43_2) (h434 : type_of% @IGBlueprint.n43_4)
    (h44 : type_of% @IGBlueprint.n44_3) (h40 : type_of% @IGBlueprint.n40_4) :
    let P := wpField p.r
    let F := sectorField p
    let Z := sectorWalls p ∘ F
    (∀ᵐ h ∂P, sectorShape K p (Z h)) ∧
    Conditional P Z F (highChordKernel K p) ∧
    ∀ z : ℂ, z ≠ 0 →
      (∀ u : ℂ, Complex.exp u = z → stripFromPair K p u) ∧
      ∀ᵐ h ∂P, pt z ∈ (highProjection K p h.rep).trace →
        ∃! j : ℤ, stripInside p (deck j z.log) h.rep :=
  n46_1_of_order K p hK hp h19 h29 h27 h275 h432 h434 h44 h40
    (fun u => arm_order K p hK hp u h19 h29 h27 h275 h432 h434 h44 h40)

end IGBlueprint.Lib.N46_1
