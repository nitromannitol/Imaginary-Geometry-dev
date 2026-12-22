import IGBlueprint.Lib.N28_2FinPerOrdB
import IGBlueprint.Lib.N28_2FinAtlas

/-!
# Node 28.2, persistence: the landing of ordinary rays

`ordLand_of`: `OrdLand k` from `SeenAll k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2FinPer

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N28_2Fin (Fine)

/-- **The landing of ordinary rays**, from their view in the reference gate. -/
theorem ordLand_of {k : ℝ} (hS : SeenAll k) : OrdLand k := by
  intro 𝒩 hc hv Ω _ U m P z θ h γ hp hF
  have hfine : ∀ᵐ x ∂P, ∀ i, Fine (around U (z i)) (γ x i) :=
    ae_all_iff.2 fun i => N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (N26_1Fin.flow_good k hF.1)
      (show (Seed.flow k 0 0).q < 4 from hF.1.2) hF.2.1 (hF.2.2.2.2.1 i)
  filter_upwards [hfine, hS 𝒩 hc hv U m P z θ h γ hp hF] with x h1 h2
  exact pairLand_of_seen hv (h1 0).isPath (h1 1).isPath h2

end IGBlueprint.Lib.N28_2FinPer
