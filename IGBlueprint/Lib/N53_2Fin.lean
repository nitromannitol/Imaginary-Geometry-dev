import IGBlueprint.Lib.N53_2FinVie
import IGBlueprint.Lib.N53_2FinWls
import IGBlueprint.Lib.N53_2FinCel

/-!
# Node 53.2: remaining intervals between successive tips

`views_of`: for every filling `G`, the clause `valid` of 53.1 for all marked cuts gives the outer views; nothing else of 53.1 is used, and it is itself the
first clause of the conclusion. `n53_2_of`: the statement of the shared repository from the last clause of 53.1. `n53_2_typed`, `n53_2_corrected`,
`n53_2_versioned`: the same from the three forms of 53.1 in `Lib/N53_1FinDefs.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib

/-- **The outer views of the marked cuts**, for a filling `G`. -/
theorem views_of (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (hK : narrow K) (hp : p.sector K)
    (h : let d := N53_1Fin.lowVisits K G p z
      ∀ᵐ h ∂wpField p.r, ∀ i, h ∈ d.visited i → ∀ n, N53_1Fin.valid G (d.thinAt K h i n)) :
    views K G p z := by
  show ∀ᵐ x ∂wpField p.r, _
  filter_upwards [cellStep K G p hK hp, wallStep K p hK hp, h] with x x1 x2 x3 i hi n
  have hv := x3 i hi n
  obtain ⟨T, l, h, hC⟩ := x1 n _ hv
  exact viewStep _ _ T l h hv hC (x2 n)

/-- **Node 53.2** in the wording of the shared repository, from the last clause of 53.1 (`filledCone`) in the same wording. -/
theorem n53_2_of
    (h53_1 : ∀ (K : ℝ) (p : Seed) (z : SeedList), narrow K → p.sector K → DenseRange z → (∀ i, z i ≠ 0) →
      ∀ᵐ h ∂wpField p.r, N53_1Fin.atField K (N36_2Fin.plainFill K) p z h)
    (K : ℝ) (p : Seed) (z : SeedList) (hK : narrow K) (hp : p.sector K) (hz : DenseRange z) (h0 : ∀ i, z i ≠ 0) :
    let d := N53_1Fin.lowVisits K (N36_2Fin.plainFill K) p z
    ∀ᵐ h ∂wpField p.r, ∀ i, h ∈ d.visited i → ∀ n, ∃ o : OuterView, valid (N36_2Fin.plainFill K) o (d.thinAt K h i n) :=
  views_of K _ p z hK hp (by
    filter_upwards [h53_1 K p z hK hp hz h0] with x hx i hi n using ((hx.2 n).2.2.2 i hi).1)

/-- From 53.1 as typed on the shared main. -/
theorem n53_2_typed (h : N53_1Fin.Typed) : Typed := n53_2_of fun K p z hK hp hz h0 => (h K p z hK hp hz h0).2.2.2

/-- From the corrected 53.1, with the remainder read up to null sets. -/
theorem n53_2_corrected (h : N53_1Fin.Corrected) : Typed := n53_2_of fun K p z hK hp hz h0 => (h K p z hK hp hz h0).2.2.2

/-- From the corrected 53.1, with the test for a measurable version. -/
theorem n53_2_versioned (h : N53_1Fin.Versioned) : Typed := n53_2_of fun K p z hK hp hz h0 => (h K p z hK hp hz h0).2.2.2

end IGBlueprint.Lib.N53_2Fin
