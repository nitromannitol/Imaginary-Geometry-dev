import IGBlueprint.Capacity
import IGBlueprint.Lib.N26_3Topology
import IGBlueprint.Lib.N26_3ProperRecover
import IGBlueprint.Lib.N26_3PlaneRecover

/-!
# Node 26.3, Stage 5: Root Assembly (`n26_3_of_premises`)

Combines:
* `recovers_plane` (strict, zero open premises!)
* `recovers_proper_of_large` (under `ProperExitPremise` from `n22_1` + `IndicesRecoverPremise` from `n26_1`)
* `scDomain_imp_thickBoundary` (strict, zero open premises!)
* `thickBoundary_imp_large` (under `ProperExitPremise` from `n22_1`)

into `n26_3_of_premises` matching the exact frozen statement of `IGBlueprint.n26_3` in
`IGBlueprint/S26Inverse.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_3

open IGBlueprint

/-- Exact root theorem for Node 26.3 (`IGBlueprint.n26_3`), parameterized only by the two
open upstream premises (`ProperExitPremise` from `n22_1` and `IndicesRecoverPremise` from `n26_1`,
needed solely when `b.U ≠ ⊤`). -/
theorem n26_3_of_premises {Ω : Type} [MeasurableSpace Ω] (b : Background) (k : ℝ)
    (P : Measure Ω) (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray)
    (hd : denseList b.U z) (hs : SameField b k P z (fun _ => θ) h γ)
    (hExitPrem : b.U ≠ ⊤ → ∀ i, ProperExitPremise (Seed.flow k 0 0) (around b.U (z i))
      (fun w => b.m (w + z i) + θ * (Seed.flow k 0 0).σ))
    (hIdxPrem : b.U ≠ ⊤ → ∀ i, IndicesRecoverPremise k (around b.U (z i))
      (fun w => b.m (w + z i) + θ * (Seed.flow k 0 0).σ)) :
    let Z := fun x => geometries b.U z (γ x)
    let large := ∀ᵐ x ∂P, ∀ i, divergent b.U (Z x i)
    (b.U = ⊤ ∨ large → Recovers P Z h) ∧
    (b.U ≠ ⊤ → ((∃ f, IsUniformization f disc (onSphere b.U)) → thickBoundary b.U) ∧
      (thickBoundary b.U → large)) := by
  refine ⟨fun hor => ?_, fun hU => ⟨fun hsc => scDomain_imp_thickBoundary hU hsc,
    fun hT => thickBoundary_imp_large hs hU hT (hExitPrem hU)⟩⟩
  by_cases hU : b.U = ⊤
  · exact recovers_plane hd hs hU
  · exact recovers_proper_of_large hd hs hU (hor.resolve_left hU) (hExitPrem hU) (hIdxPrem hU)

end IGBlueprint.Lib.N26_3
