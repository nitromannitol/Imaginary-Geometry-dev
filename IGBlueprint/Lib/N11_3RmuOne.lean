import IGBlueprint.Lib.N11_3RmuTrn
import IGBlueprint.Lib.N11_1Wid

/-!
# Node 11.4: the single transition with the repaired clause, without hypotheses

`n11_1W`: node 11.1 in the words of `N11_4GateDefs`, from `n11_1_wide`. With `n11_3WU` this closes `SingleWU`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_3Rmu

open IGBlueprint IGBlueprint.Lib.N11_4

/-- The hypothesis `N11_1W` of `N11_4GateDefs` holds. -/
theorem n11_1W : N11_1W := by
  intro k δ B hk hd hB n N
  obtain ⟨M, g, ok, m, hM, h1, h2⟩ := N11_1Wid.n11_1_wide k δ B hk hd hB n N
  refine ⟨M, g, ok, m, hM, fun C hC => h1 C (valid'_of hd hC), fun ε hε => ?_⟩
  obtain ⟨R, hR, h3⟩ := h2 ε hε
  refine ⟨R, hR, fun C hC c hc => ?_⟩
  obtain ⟨a1, a2⟩ := h3 C (valid'_of hd hC) c hc
  exact ⟨a1, fun E hE => a2 E (valid'_of hd hE)⟩

/-- **The single transition with the repaired clause**, no hypotheses. -/
theorem singleWU_closed : SingleWU := singleWU n11_1W n11_3WU

end IGBlueprint.Lib.N11_3Rmu
